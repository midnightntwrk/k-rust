//! Versioned JSON wire contracts v1 for the JavaScript hosts; converters only.

#![deny(clippy::wildcard_enum_match_arm)]

use serde::{Deserialize, Serialize};
use serde_json::{Value, value::RawValue};

use super::{
    BackendError, ConditionAtomOutput, ConditionNodeOutput, ConditionRecordOutput,
    ExecutionCandidateOutput, ExecutionLeaf, ExecutionMark, ExecutionRemainderOutput,
    ExecutionResult, MarkFactsOutput, RecordedBindingOutput, RecordedValueOutput,
    RuleConditionsOutput, RunCoverageOutput, TraceEntry, halt_reason, trace_entry,
};
use crate::kore::{ast::Pattern as KorePattern, json as kore_json};
use k_rust_backend::{
    builtin::{BuiltinEffect, BuiltinError},
    definition::{BackendDefinition, HookedSymbols},
    diagnostic::{self, BackendDiagnostic},
    externalize::{self, UnwritableValue},
    rewrite::{AppliedRule, HaltReason, IndeterminateReason, ProbeMark, RemainderBranch},
    rule::RuleOrigin,
    search::{
        IncompleteSearch, PathSearchResult as BackendPathSearchResult, PathWitness,
        PatternPathSearchResult as BackendPatternPathSearchResult,
        PatternSearchResult as BackendPatternSearchResult, ResultModality, SearchEnd,
        SearchResult as BackendSearchResult, SearchState,
    },
    simplify::{
        BudgetSubject, ConditionIndeterminacy, ContradictedTotal,
        DEFAULT_MAX_SIMPLIFICATION_ITERATIONS, SimplificationError,
    },
    smt::{Satisfiability, SmtError, TranslationError},
    stop::StopCause,
    substitution::Substitution,
    term::{Sort, Term},
    transition::{
        EvaluationClass, EvaluationObservation, ObservationEvent, TransitionClass, TransitionId,
        TransitionObservation, UncommittedObservation, UncommittedReason,
    },
};
#[cfg(feature = "measure")]
use k_rust_kore::measure::{self, Counter};

/// The version of the backend wire schema: the shape of the requests and responses of
/// [`Backend`](super::Backend)'s JSON operations, which carry it as `schemaVersion`; a request
/// with another number is refused. It moves only for a schema change, and stays 1 for additive
/// fields and variants (`docs/compatibility.md` records the schema changes made at version 1);
/// a change of what an operation computes leaves it as it is, and the k-rust revision covers
/// that ("Format versions" in `docs/compatibility.md`).
pub const BACKEND_SCHEMA_VERSION: u32 = 1;

/// The backend classification of a compiled axiom.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CompiledRuleKind {
    Rewrite,
    FunctionEquation,
    Simplification,
    Definedness,
}

/// One KORE axiom sentence the backend loaded: its source and location attributes, when
/// present, and its place in the KORE definition.
///
/// `source` and `location` say where the author wrote the sentence, but a sentence need not
/// carry them (a hand-written or compiler-generated axiom), and two sentences may carry the
/// same ones. `sentence` is the sentence's place in the KORE definition the backend was given,
/// which no other sentence shares, so it tells apart axioms that share both their id and their
/// position, `UNKNOWN` axioms that carry neither attribute among them.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct CompiledRuleOriginOutput {
    pub source: Option<String>,
    pub location: Option<String>,
    /// Omitted for a sentence the backend read on its own rather than from its definition.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sentence: Option<CompiledRuleSentenceOutput>,
}

/// The place of an axiom sentence in the KORE definition the backend was given: the module
/// that declares it and its zero-based index in that module's sentence list, in which every
/// sentence counts, whatever its kind (an import, a sort or a symbol declaration as well).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct CompiledRuleSentenceOutput {
    pub module: String,
    pub index: usize,
}

impl From<&RuleOrigin> for CompiledRuleOriginOutput {
    fn from(origin: &RuleOrigin) -> Self {
        Self {
            source: origin.source.clone(),
            location: origin.location.clone(),
            sentence: origin
                .sentence
                .as_ref()
                .map(|(module, index)| CompiledRuleSentenceOutput {
                    module: module.to_string(),
                    index: *index,
                }),
        }
    }
}

/// An application of a symbol declared `total` (or `functional`) that one of its equations
/// reduced to bottom (`k_rust_backend::simplify::ContradictedTotal`).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct ContradictedTotalOutput<K = Value> {
    /// The KORE name of the symbol whose attribute is contradicted.
    pub symbol: String,
    /// The K label that name encodes (`tDiv(_)_M_Int_Int`, or the `symbol(...)` name), as the
    /// CLI prints it; absent when the KORE name is not a label encoding.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub k_label: Option<String>,
    /// The equation's compiled id, as in the rule catalog.
    pub rule_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rule_label: Option<String>,
    /// Where the equation is written, when the KORE carries it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub origin: Option<CompiledRuleOriginOutput>,
    /// The application the equation rewrote (KORE JSON).
    pub application: K,
    /// The undefined term the equation's result reached (KORE JSON).
    pub undefined: K,
    /// The facts of the text that state the application exactly one value, and what gives it
    /// none ([`OneValueFactsOutput`]). Absent only from a producer that does not write it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub one_value: Option<OneValueFactsOutput>,
}

/// The two halves of a contradicted `total` claim, as `k_rust_backend::simplify::ContradictedTotal`
/// records them: which facts of the text state the application exactly one value
/// (`k_rust_backend::simplify::OneValueFacts`; each by itself, with the no value, leaves the text
/// no model), and whether the no value is an equation's condition refuted
/// (`k_rust_backend::simplify::NoValueSource::EquationCondition`). A reader names the entries of
/// the no model by them (`crate::direct_answer::claim_reason`).
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct OneValueFactsOutput {
    /// `function{}()` beside `total{}()` (kk:t465-total-with-function).
    pub total_attribute: bool,
    /// A written one-value sentence at the application's instance
    /// (kk:t836-written-facts-no-denotation (c)).
    pub written_sentence: bool,
    /// `functional{}()` alone, under kk:t397-functional-attribute-alone's `functional-axiom`,
    /// which the step that concluded the one value took and recorded on the path.
    pub functional_axiom: bool,
    /// The no value is the equation's condition, its `ensures`, false at the instance
    /// (kk:t190-eq-ens-total): not a `\bottom` right side, a term the result reached, or a hook.
    /// Carried here, beside the facts, so that the record's shape stays one optional field.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub by_condition: bool,
}

impl From<&ContradictedTotal> for OneValueFactsOutput {
    fn from(contradicted: &ContradictedTotal) -> Self {
        let facts = contradicted.one_value;
        Self {
            total_attribute: facts.total_attribute,
            written_sentence: facts.written_sentence,
            functional_axiom: facts.functional_axiom,
            by_condition: contradicted.source
                == k_rust_backend::simplify::NoValueSource::EquationCondition,
        }
    }
}

pub(super) fn contradicted_total_output<K: WireKore>(
    contradicted: &ContradictedTotal,
) -> Result<ContradictedTotalOutput<K>, BackendError> {
    Ok(ContradictedTotalOutput {
        symbol: contradicted.symbol().to_owned(),
        k_label: crate::kast::identifier::decode_label(contradicted.symbol())
            .ok()
            .filter(|label| label != contradicted.symbol()),
        rule_id: contradicted.rule_id.clone(),
        rule_label: contradicted.label.clone(),
        origin: contradicted.origin.as_ref().map(Into::into),
        application: encode_term(&contradicted.application)?,
        undefined: encode_term(&contradicted.undefined_term)?,
        one_value: Some(contradicted.into()),
    })
}

/// The kind of claim a [`ContradictedClaimOutput`] names.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ContradictedClaimKind {
    /// A symbol declared `total` (or `functional`) whose own equation reduced an application to
    /// defined arguments to bottom; the record carries the fields of [`ContradictedTotalOutput`].
    Total,
    /// A rewrite rule declared `preserves-definedness` whose result term, as a step that applied
    /// it built it, the normalization found `\bottom`; the record names the rule (`ruleId`,
    /// `ruleLabel`, `origin`), its result term (`application`) and where it was found `\bottom`
    /// (`undefined`), and has no `symbol`.
    PreservesDefinedness,
    /// An unconditional ceil equation `\ceil(l) = \top` that states an application defined which
    /// an equation of the definition, applied to it, reduced to `\bottom`; the record names the
    /// ceil equation (`ruleId`, `ruleLabel`, `origin`), the application (`application`) and where
    /// its evaluation found `\bottom` (`undefined`), and has no `symbol`.
    CeilEquation,
    /// Two function equations of one priority group, not all `owise`, that both apply at one
    /// application with values that share no element, one of them non-empty
    /// (`k_rust_backend::path_facts::ContradictedTie`): the record names the first equation
    /// (`ruleId`, `ruleLabel`, `origin`), the application, which has no allowed denotation
    /// (`application` and `undefined`), and the sibling and both values (`tie`).
    EquationTie,
    /// [`Self::EquationTie`] where every equation of the group is marked `owise{}()` and nothing
    /// else.
    OwiseTie,
}

/// The sibling and the two values of a tie record ([`ContradictedClaimKind::EquationTie`],
/// [`ContradictedClaimKind::OwiseTie`]).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct TieOutput<K = Value> {
    pub other_rule_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub other_rule_label: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub other_origin: Option<CompiledRuleOriginOutput>,
    /// The first equation's value, then the sibling's.
    pub values: Vec<K>,
}

/// Who observed a run-level record (`k_rust_backend::path_facts::ObservedIn`): the load of the
/// definition, whose records are facts about the definition on the result's lists only, or the
/// run that reports it.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ObservedInOutput {
    Load,
    Run,
}

impl From<k_rust_backend::path_facts::ObservedIn> for ObservedInOutput {
    fn from(observed_in: k_rust_backend::path_facts::ObservedIn) -> Self {
        match observed_in {
            k_rust_backend::path_facts::ObservedIn::Load => Self::Load,
            k_rust_backend::path_facts::ObservedIn::Run => Self::Run,
        }
    }
}

/// A claim of the definition that an evaluation of the run found contradicted by the
/// definition's own equations (`k_rust_backend::path_facts::ContradictedClaim`): a leaf's
/// `contradicted-claim` path fact and an entry of the result's `contradictedClaims`.
///
/// For `claim: total`, `symbol` to `undefined` are those of [`ContradictedTotalOutput`]: the
/// contradicted symbol, the equation that reduced the application to bottom, the application and
/// the undefined term. For `claim: preserves-definedness`, `ruleId`, `ruleLabel` and `origin`
/// name the rule whose attribute is contradicted, `application` is its result term as the step
/// built it (for a disjunctive right-hand side, the first alternative's; every alternative's is
/// `\bottom`) and `undefined` the undefined term its normalization reached: a subterm of it or
/// of a callee's equation result, or where it found `\bottom` otherwise; `symbol` and `kLabel`
/// are absent. For `claim: ceil-equation`, `ruleId`, `ruleLabel` and `origin` name the ceil
/// equation `\ceil(l) = \top` whose claim is contradicted, `application` the instance of `l` it
/// states defined, which an equation of the definition reduced, and `undefined` where that
/// evaluation found `\bottom`; `symbol` and `kLabel` are absent.
/// `rewriteRule*` name the rewrite rule whose attempt (match, conditions, right-hand side) or
/// whose successor's normalization observed it, absent when no rule's work did (an initial
/// state's normalization, the load). `ground` says whether the application is variable-free and
/// the work that refuted the claim depended on nothing that may differ between models: it noted
/// no path fact but ground records (no value the definition leaves open, for one) and assumed
/// nothing but `\top` (for `total`, no constraint of the state and no path condition; for
/// `preserves-definedness`, every constraint of the step simplified to `\top`, so its `requires`
/// was decided rather than carried): a ground record shows that the claim is false at that input
/// in every model that agrees with the request's inputs (on the I/O route, the console state too)
/// and with k-rust's order of console effects; a non-ground one rests on something that may not
/// hold in every model, and shows nothing. `observedIn` says whether the definition's load or
/// this run observed it; a leaf's records are always `run`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct ContradictedClaimOutput<K = Value> {
    pub claim: ContradictedClaimKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub symbol: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub k_label: Option<String>,
    pub rule_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rule_label: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub origin: Option<CompiledRuleOriginOutput>,
    pub application: K,
    pub undefined: K,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rewrite_rule_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rewrite_rule_label: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rewrite_rule_origin: Option<CompiledRuleOriginOutput>,
    pub ground: bool,
    pub observed_in: ObservedInOutput,
    /// For a tie record ([`ContradictedClaimKind::EquationTie`],
    /// [`ContradictedClaimKind::OwiseTie`]), the sibling and the two values; absent otherwise.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tie: Option<Box<TieOutput<K>>>,
    /// `true` for a `ceil-equation` record whose ceil equation is a claim no site applies
    /// (`k_rust_backend::path_facts::ContradictedCeilEquation::withheld_claim`: it carries
    /// `simplification`, a claim by kk:t217, and no row decides it at its hooked head): a
    /// diagnostic about the text. No step of the run rests on it, since none applied it, and it
    /// bears on no verdict, of the run or of whether the text has a model. Absent otherwise.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub withheld_claim: bool,
    /// `true` for a `ceil-equation` record whose ceil equation is an axiom
    /// (`k_rust_backend::path_facts::ContradictedCeilEquation::axiom`: it carries no
    /// `simplification`, so it is a sentence of the theory, true in every model, kk:t217
    /// [ruling.kore]). A ground such record is a refutation of a sentence of the text at an input
    /// that exists, so the text has no model; a non-ground one rests on the path's condition, as a
    /// non-ground `total` record does. Never `true` together with `withheldClaim`. Absent
    /// otherwise.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub axiom: bool,
    /// For a `total` record, what states the application one value and what gives it none
    /// ([`OneValueFactsOutput`]); absent for every other kind.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub one_value: Option<OneValueFactsOutput>,
}

pub(super) fn contradicted_claim_output<K: WireKore>(
    claim: &k_rust_backend::path_facts::ContradictedClaim,
) -> Result<ContradictedClaimOutput<K>, BackendError> {
    let tie = match claim.equation_tie() {
        Some(tie) => Some(Box::new(TieOutput {
            other_rule_id: tie.other_rule_id.clone(),
            other_rule_label: tie.other_label.clone(),
            other_origin: tie.other_origin.as_ref().map(Into::into),
            values: tie
                .values
                .iter()
                .map(encode_term)
                .collect::<Result<Vec<_>, _>>()?,
        })),
        None => None,
    };
    let one_value = claim.total().map(OneValueFactsOutput::from);
    let (kind, symbol, k_label, rule_id, rule_label, origin, application, undefined) =
        match &claim.claim {
            k_rust_backend::path_facts::Claim::Total(total) => {
                let ContradictedTotalOutput {
                    symbol,
                    k_label,
                    rule_id,
                    rule_label,
                    origin,
                    application,
                    undefined,
                    one_value: _,
                } = contradicted_total_output(total)?;
                (
                    ContradictedClaimKind::Total,
                    Some(symbol),
                    k_label,
                    rule_id,
                    rule_label,
                    origin,
                    application,
                    undefined,
                )
            }
            k_rust_backend::path_facts::Claim::PreservesDefinedness(preservation) => (
                ContradictedClaimKind::PreservesDefinedness,
                None,
                None,
                preservation.rule_id.clone(),
                preservation.label.clone(),
                preservation.origin.as_ref().map(Into::into),
                encode_term(&preservation.instance)?,
                encode_term(&preservation.undefined_term)?,
            ),
            k_rust_backend::path_facts::Claim::CeilEquation(ceil) => (
                ContradictedClaimKind::CeilEquation,
                None,
                None,
                ceil.rule_id.clone(),
                ceil.label.clone(),
                ceil.origin.as_ref().map(Into::into),
                encode_term(&ceil.application)?,
                encode_term(&ceil.undefined_term)?,
            ),
            // The application is where no allowed denotation is left: both `application` and
            // `undefined` name it.
            k_rust_backend::path_facts::Claim::EquationTie(tie) => (
                if tie.owise {
                    ContradictedClaimKind::OwiseTie
                } else {
                    ContradictedClaimKind::EquationTie
                },
                None,
                None,
                tie.rule_id.clone(),
                tie.label.clone(),
                tie.origin.as_ref().map(Into::into),
                encode_term(&tie.application)?,
                encode_term(&tie.application)?,
            ),
            _ => unreachable!("every claim kind of this backend is written"),
        };
    Ok(ContradictedClaimOutput {
        claim: kind,
        symbol,
        k_label,
        rule_id,
        rule_label,
        origin,
        application,
        undefined,
        rewrite_rule_id: claim.rule.as_ref().map(|rule| rule.unique_id.clone()),
        rewrite_rule_label: claim.rule.as_ref().and_then(|rule| rule.label.clone()),
        rewrite_rule_origin: claim
            .rule
            .as_ref()
            .and_then(|rule| rule.origin.as_ref())
            .map(Into::into),
        ground: claim.ground,
        observed_in: claim.observed_in.into(),
        tie,
        withheld_claim: claim
            .ceil_equation()
            .is_some_and(|ceil| ceil.withheld_claim),
        axiom: claim.ceil_equation().is_some_and(|ceil| ceil.axiom),
        one_value,
    })
}

/// What k-rust found of the definedness of an operand a short-circuiting reading skips
/// (`k_rust_backend::path_facts::ReadingOutcome`).
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ReadingOutcomeOutput {
    /// The operand is `\bottom` in k-rust's run, so the strict application is.
    Undefined,
    /// k-rust kept the operand's definedness as an open condition.
    Undecided,
}

/// A place where the run used the strict definedness of an operand that a short-circuiting
/// reading skips, and did not find it defined (`k_rust_backend::path_facts::ShortCircuitReading`;
/// docs/compatibility.md, "Short-circuit readings"): an entry of the result's
/// `shortCircuitReadings`, a fact of the run only.
///
/// `operator` is the hook of the application whose operand it is (`KEQUAL.ite`, `BOOL.andThen`,
/// `BOOL.orElse`, `BOOL.and`, `BOOL.or`, `BOOL.implies`), absent where the reading is the
/// decision of a deferred definedness atom, which does not know its operator. `head` is the KORE
/// symbol at the root of `operand`, absent for a variable, a domain value, a collection, an
/// injection or a conjunction. `operand` is one instance of the operand (for a deferred atom's
/// decision, of its subject), an example: two readings that differ only in it are one entry.
/// `written` is the operand as the application wrote it, where it differs from `operand` (the
/// right operand of `andBool`, `orBool` or `impliesBool` before its simplification), and
/// `openAtom` the subject of the first definedness atom left open that made the reading
/// `undecided`; both are examples as `operand` is, absent where the site has none.
/// `rewriteRule*` name the rewrite rule whose work used the definedness (its attempt or its
/// successor's normalization, or the work a memo served the evaluation to), absent for work
/// outside every rule's scope (an initial state's normalization, a step's remainder or a leaf's
/// constraints, the load). `observedIn` says whether the
/// definition's load or this run noted it.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct ShortCircuitReadingOutput<K = Value> {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub operator: Option<String>,
    pub outcome: ReadingOutcomeOutput,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub head: Option<String>,
    pub operand: K,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub written: Option<K>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub open_atom: Option<K>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rewrite_rule_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rewrite_rule_label: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rewrite_rule_origin: Option<CompiledRuleOriginOutput>,
    pub observed_in: ObservedInOutput,
}

pub(super) fn short_circuit_reading_output<K: WireKore>(
    reading: &k_rust_backend::path_facts::ShortCircuitReading,
) -> Result<ShortCircuitReadingOutput<K>, BackendError> {
    Ok(ShortCircuitReadingOutput {
        operator: reading.operator.as_deref().map(str::to_owned),
        outcome: match reading.outcome {
            k_rust_backend::path_facts::ReadingOutcome::Undefined => {
                ReadingOutcomeOutput::Undefined
            }
            k_rust_backend::path_facts::ReadingOutcome::Undecided => {
                ReadingOutcomeOutput::Undecided
            }
        },
        head: reading.head.as_deref().map(str::to_owned),
        operand: encode_term(&reading.operand)?,
        written: reading.written.as_ref().map(encode_term).transpose()?,
        open_atom: reading.open_atom.as_ref().map(encode_term).transpose()?,
        rewrite_rule_id: reading.rule.as_ref().map(|rule| rule.unique_id.clone()),
        rewrite_rule_label: reading.rule.as_ref().and_then(|rule| rule.label.clone()),
        rewrite_rule_origin: reading
            .rule
            .as_ref()
            .and_then(|rule| rule.origin.as_ref())
            .map(Into::into),
        observed_in: reading.observed_in.into(),
    })
}

/// One compiled rule, after equivalent written axioms have been collapsed.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct CompiledRuleOutput {
    pub id: String,
    pub kind: CompiledRuleKind,
    pub executable: bool,
    pub label: Option<String>,
    /// The rule's rank, at most `k_rust_kore::names::MAX_RULE_PRIORITY` (2^53 - 1), so that a
    /// JavaScript `number` holds it exactly.
    pub priority: u64,
    pub origins: Vec<CompiledRuleOriginOutput>,
    pub shared_identity: bool,
}

pub(super) fn validate_schema_version(schema_version: u32) -> Result<(), BackendError> {
    if schema_version == BACKEND_SCHEMA_VERSION {
        Ok(())
    } else {
        Err(BackendError::new(format!(
            "unsupported backend schema version {schema_version}; supported version 1"
        )))
    }
}

#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum SearchTypeArg {
    #[default]
    Final,
    All,
    OneStep,
    OneOrMoreSteps,
}

/// How a run, search or proof reads the parameters of KCore's registry (wire `readingMode`,
/// `k_rust_backend::open_point::ReadingMode`): `default` (when absent) steps on a decided
/// parameter's default or policy pick and lists it in the `readings` of every state, leaf or
/// result whose path took it; `strict` stops at such a step, taking no reading of it (an
/// `open-point` cause naming the parameter). A run stops so at an undecided parameter in both
/// modes. Conformance gates and reference
/// differentials ask for `strict`.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ReadingModeArg {
    #[default]
    Default,
    Strict,
}

impl ReadingModeArg {
    /// The wire's mode of the backend's `mode`.
    #[must_use]
    pub const fn of(mode: k_rust_backend::open_point::ReadingMode) -> Self {
        match mode {
            k_rust_backend::open_point::ReadingMode::Default => Self::Default,
            k_rust_backend::open_point::ReadingMode::Strict => Self::Strict,
        }
    }
}

impl From<ReadingModeArg> for k_rust_backend::open_point::ReadingMode {
    fn from(mode: ReadingModeArg) -> Self {
        match mode {
            ReadingModeArg::Default => Self::Default,
            ReadingModeArg::Strict => Self::Strict,
        }
    }
}

/// A reading of a parameter of KCore's registry that a request's start state rests on (an
/// element of wire `startReadings`, `ExecuteRequest::start_readings`,
/// [`SearchRequest::start_readings`] and [`SearchPatternRequest::start_readings`]): the
/// parameter's and the reading's registry names, the
/// shape of a result's `readings` and of the `readings` the napi binding's `kompiledStart`
/// returns, so those pass through unchanged.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct StartReadingArg {
    pub parameter: String,
    pub reading: String,
}

/// Deserializes a KORE JSON pattern field of a host request.
///
/// The field's JSON text is captured without building a generic JSON value: serde_json scans a
/// [`RawValue`] with an explicit stack and no recursion limit. The captured text is then decoded
/// by the iterative KORE JSON codec. Neither step depends on the pattern's depth, so a deep
/// pattern is decoded and a malformed one of any depth is an ordinary deserialization error.
pub fn deserialize_kore_pattern<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<KorePattern, D::Error> {
    let raw = Box::<RawValue>::deserialize(deserializer)?;
    kore_json::from_str(raw.get())
        .map_err(|error| serde::de::Error::custom(format!("invalid KORE JSON: {error}")))
}

/// Deserializes a list of KORE JSON envelopes ([`deserialize_kore_pattern`]).
pub fn deserialize_kore_patterns<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Vec<KorePattern>, D::Error> {
    let raw = Vec::<Box<RawValue>>::deserialize(deserializer)?;
    raw.iter()
        .map(|raw| {
            kore_json::from_str(raw.get())
                .map_err(|error| serde::de::Error::custom(format!("invalid KORE JSON: {error}")))
        })
        .collect()
}

/// Deserializes a list of element variables, each a KORE JSON envelope of the variable
/// ([`deserialize_kore_pattern`]).
pub fn deserialize_kore_variables<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Vec<crate::kore::ast::Variable>, D::Error> {
    let raw = Vec::<Box<RawValue>>::deserialize(deserializer)?;
    raw.iter()
        .map(|raw| {
            let pattern = kore_json::from_str(raw.get())
                .map_err(|error| serde::de::Error::custom(format!("invalid KORE JSON: {error}")))?;
            if let KorePattern::Variable(
                variable @ crate::kore::ast::Variable {
                    kind: crate::kore::ast::VariableKind::Element,
                    ..
                },
            ) = &pattern
            {
                Ok(variable.clone())
            } else {
                Err(serde::de::Error::custom(
                    "a chain variable is a KORE element variable",
                ))
            }
        })
        .collect()
}

/// Deserializes a host request from JSON text.
///
/// Every KORE field of the facade's requests is decoded by [`deserialize_kore_pattern`], so
/// serde's recursion limit stays on for the rest of the request: a value nested more deeply
/// than that limit in any other field is an ordinary error.
pub fn deserialize_request<T: serde::de::DeserializeOwned>(json: &str) -> Result<T, BackendError> {
    serde_json::from_str(json).map_err(|error| BackendError::new(error.to_string()))
}

pub(super) fn default_max_simplification_iterations() -> usize {
    DEFAULT_MAX_SIMPLIFICATION_ITERATIONS
}

#[derive(Clone, Debug, Deserialize, PartialEq)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct SearchRequest {
    /// A KORE JSON envelope on the wire ([`deserialize_kore_pattern`]).
    #[serde(deserialize_with = "deserialize_kore_pattern")]
    pub state: KorePattern,
    #[serde(default)]
    pub module_name: Option<String>,
    #[serde(default)]
    pub search_type: SearchTypeArg,
    #[serde(default)]
    pub max_depth: Option<u64>,
    #[serde(default)]
    pub max_breadth: Option<usize>,
    #[serde(default)]
    pub max_results: Option<usize>,
    #[serde(default = "default_max_simplification_iterations")]
    pub max_simplification_iterations: usize,
    /// How the search reads the parameters of KCore's registry ([`ReadingModeArg`]).
    #[serde(default)]
    pub reading_mode: ReadingModeArg,
    /// The named readings the search runs under, each a reading id
    /// `kk:<entry>[/<point>]#<reading>` (`k_rust_backend::open_point::NamedReadings`): at a
    /// point they name the search takes their reading, in either mode, and every state records
    /// them; elsewhere it reads as `reading_mode` says. Absent or empty, none. An id that names
    /// no reading, two readings of one point, or a reading krust has no path for is refused
    /// before the search runs (`BackendErrorKind::InvalidReadings`,
    /// `BackendErrorKind::ReadingNotApplied`).
    #[serde(default)]
    pub readings: Vec<String>,
    /// The readings the search's start state rests on (wire `startReadings`), as
    /// `ExecuteRequest::start_readings` states them: absent, the caller wrote the state and krust
    /// took no reading of its content.
    #[serde(default)]
    pub start_readings: Vec<StartReadingArg>,
    #[serde(default = "super::default_backend_schema_version")]
    pub schema_version: u32,
}

impl SearchRequest {
    /// A request from `state` with every other field at its wire default.
    pub fn new(state: KorePattern) -> Self {
        Self {
            state,
            module_name: None,
            search_type: SearchTypeArg::Final,
            max_depth: None,
            max_breadth: None,
            max_results: None,
            max_simplification_iterations: DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
            reading_mode: ReadingModeArg::Default,
            readings: Vec::new(),
            start_readings: Vec::new(),
            schema_version: BACKEND_SCHEMA_VERSION,
        }
    }

    pub fn validate_schema(&self) -> Result<(), BackendError> {
        validate_schema_version(self.schema_version)
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct SearchPatternRequest {
    /// A KORE JSON envelope on the wire ([`deserialize_kore_pattern`]).
    #[serde(deserialize_with = "deserialize_kore_pattern")]
    pub state: KorePattern,
    #[serde(deserialize_with = "deserialize_kore_pattern")]
    pub pattern: KorePattern,
    #[serde(default)]
    pub module_name: Option<String>,
    #[serde(default)]
    pub search_type: SearchTypeArg,
    #[serde(default)]
    pub max_depth: Option<u64>,
    #[serde(default)]
    pub max_breadth: Option<usize>,
    #[serde(default)]
    pub max_results: Option<usize>,
    #[serde(default = "default_max_simplification_iterations")]
    pub max_simplification_iterations: usize,
    /// How the search reads the parameters of KCore's registry ([`ReadingModeArg`]).
    #[serde(default)]
    pub reading_mode: ReadingModeArg,
    /// The named readings the search runs under, as [`SearchRequest::readings`] states them.
    #[serde(default)]
    pub readings: Vec<String>,
    /// The readings the search's start state rests on (wire `startReadings`), as
    /// [`SearchRequest::start_readings`] states them: absent, krust took no reading of the
    /// state's content. The target pattern is no start: nothing is read of it here.
    #[serde(default)]
    pub start_readings: Vec<StartReadingArg>,
    #[serde(default = "super::default_backend_schema_version")]
    pub schema_version: u32,
}

impl SearchPatternRequest {
    /// A request from `state` and the target `pattern` with every other field at its wire
    /// default.
    pub fn new(state: KorePattern, pattern: KorePattern) -> Self {
        let search = SearchRequest::new(state);
        Self {
            state: search.state,
            pattern,
            module_name: search.module_name,
            search_type: search.search_type,
            max_depth: search.max_depth,
            max_breadth: search.max_breadth,
            max_results: search.max_results,
            max_simplification_iterations: search.max_simplification_iterations,
            reading_mode: search.reading_mode,
            readings: search.readings,
            start_readings: search.start_readings,
            schema_version: search.schema_version,
        }
    }

    pub fn validate_schema(&self) -> Result<(), BackendError> {
        validate_schema_version(self.schema_version)
    }
}

/// Multi-target pattern search request ([`super::Backend::search_patterns_kore`]).
#[derive(Clone, Debug, Deserialize, PartialEq)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct SearchPatternsRequest {
    /// A KORE JSON envelope on the wire ([`deserialize_kore_pattern`]).
    #[serde(deserialize_with = "deserialize_kore_pattern")]
    pub state: KorePattern,
    /// Target patterns to match against selected states, in order.
    #[serde(deserialize_with = "deserialize_kore_patterns")]
    pub targets: Vec<KorePattern>,
    #[serde(default)]
    pub module_name: Option<String>,
    #[serde(default)]
    pub search_type: SearchTypeArg,
    #[serde(default)]
    pub max_depth: Option<u64>,
    #[serde(default)]
    pub max_breadth: Option<usize>,
    #[serde(default)]
    pub max_results: Option<usize>,
    #[serde(default = "default_max_simplification_iterations")]
    pub max_simplification_iterations: usize,
    /// How the search reads the parameters of KCore's registry ([`ReadingModeArg`]).
    #[serde(default)]
    pub reading_mode: ReadingModeArg,
    /// The named readings the search runs under, as [`SearchRequest::readings`] states them.
    #[serde(default)]
    pub readings: Vec<String>,
    /// The readings the search's start state rests on (wire `startReadings`), as
    /// [`SearchRequest::start_readings`] states them.
    #[serde(default)]
    pub start_readings: Vec<StartReadingArg>,
    #[serde(default = "super::default_backend_schema_version")]
    pub schema_version: u32,
}

impl SearchPatternsRequest {
    /// A request from `state` and `targets` with every other field at its wire default.
    pub fn new(state: KorePattern, targets: Vec<KorePattern>) -> Self {
        let search = SearchRequest::new(state);
        Self {
            state: search.state,
            targets,
            module_name: search.module_name,
            search_type: search.search_type,
            max_depth: search.max_depth,
            max_breadth: search.max_breadth,
            max_results: search.max_results,
            max_simplification_iterations: search.max_simplification_iterations,
            reading_mode: search.reading_mode,
            readings: search.readings,
            start_readings: search.start_readings,
            schema_version: search.schema_version,
        }
    }

    pub fn validate_schema(&self) -> Result<(), BackendError> {
        validate_schema_version(self.schema_version)
    }
}

/// An opt-in observed operation and its atomic rule filter.
#[derive(Clone, Debug, Deserialize, PartialEq)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct ObservedRequest<T> {
    pub request: T,
    /// An optional event allowlist; an empty list emits no events but retains every branch identity.
    #[serde(default)]
    pub rules: Option<Vec<String>>,
}

/// What an `execute` answers when a cancellation ends it ([`super::ExecuteRequest::cancelled_result`]).
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CancelledResultOutput {
    /// `Ok` with the leaves finished before the cancellation and the stopped state as a
    /// `cancelled` leaf.
    #[default]
    Partial,
    /// `Err` with the cancellation's cause, and no leaf is built after the cancellation is
    /// observed.
    Error,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ResultModalityOutput {
    StateSet,
    PathSet,
}

impl From<ResultModality> for ResultModalityOutput {
    fn from(modality: ResultModality) -> Self {
        match modality {
            ResultModality::StateSet => Self::StateSet,
            ResultModality::PathSet => Self::PathSet,
        }
    }
}

impl From<ResultModalityOutput> for ResultModality {
    fn from(modality: ResultModalityOutput) -> Self {
        match modality {
            ResultModalityOutput::StateSet => Self::StateSet,
            ResultModalityOutput::PathSet => Self::PathSet,
        }
    }
}

#[derive(Clone, Debug, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct TransitionIdOutput {
    pub rule: String,
    pub target: String,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct SearchStateOutput<K = Value> {
    pub state: K,
    /// The backend diagnostics of the path in `trace`, each distinct diagnostic once, in the
    /// order the path first met them; omitted when the path emitted none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub diagnostics: Vec<BackendDiagnosticOutput<K>>,
    /// The readings of open parameters the path's steps took ([`ReadingOutput`]); omitted when
    /// none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub readings: Vec<ReadingOutput>,
    pub depth: u64,
    pub trace: Vec<TraceEntry>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub branch: Vec<TransitionIdOutput>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub observations: Vec<ObservationEventOutput<K>>,
    /// The first collection value the state holds that has no writing in the text's symbols
    /// ([`UnwritableOutput`]); omitted when every value it holds has one. When present, `state`
    /// is not the state's writing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unwritable: Option<UnwritableOutput>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct PathWitnessOutput<K = Value> {
    pub id: Vec<TransitionIdOutput>,
    pub state: K,
    /// The backend diagnostics of this witness's path, as for `SearchStateOutput::diagnostics`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub diagnostics: Vec<BackendDiagnosticOutput<K>>,
    /// The readings of open parameters the path's steps took ([`ReadingOutput`]); omitted when
    /// none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub readings: Vec<ReadingOutput>,
    pub depth: u64,
    pub trace: Vec<TraceEntry>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub observations: Vec<ObservationEventOutput<K>>,
    /// As [`SearchStateOutput::unwritable`]; omitted when the witness's state holds no value
    /// without a writing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unwritable: Option<UnwritableOutput>,
}

/// The catalogue entry that rules which symbols play a collection role:
/// kk:t794-collection-sort-keys rules that a collection's unit, element and concatenation are
/// the symbols at its sort hooked with the role's hook, so a sort with no such symbol has no
/// writing for the values that need the role.
pub const UNWRITABLE_ENTRY: &str = "kk:t794-collection-sort-keys";

/// A collection role a value's writing needs.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CollectionRoleOutput {
    Unit,
    Element,
    Concat,
}

impl From<k_rust_backend::builtin::CollectionRole> for CollectionRoleOutput {
    fn from(role: k_rust_backend::builtin::CollectionRole) -> Self {
        use k_rust_backend::builtin::CollectionRole;
        match role {
            CollectionRole::Unit => Self::Unit,
            CollectionRole::Element => Self::Element,
            CollectionRole::Concat => Self::Concat,
        }
    }
}

/// A reported state holds a collection value that has no writing in the text's symbols
/// (`k_rust_backend::definition::BackendDefinition::unwritable_value`): writing it needs `role`
/// of the collection sort `sort`, and no symbol of the signature plays that role, since a symbol
/// plays a role only by the role's hook ([`UNWRITABLE_ENTRY`]). The value is settled; only its
/// writing is missing, so the state's KORE, which writes the value with the plain symbol the
/// sort's key names for the role, states another value. kore.k names such an end
/// `unwritable(<sort>, <entry>)`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct UnwritableOutput {
    /// The collection sort, as KORE text.
    pub sort: String,
    /// The first role, in unit, element, concatenation order, that writing the value needs and
    /// that no symbol plays.
    pub role: CollectionRoleOutput,
    /// [`UNWRITABLE_ENTRY`].
    pub entry: String,
}

impl From<&UnwritableValue> for UnwritableOutput {
    fn from(value: &UnwritableValue) -> Self {
        Self {
            sort: externalize::sort(&value.sort).to_string(),
            role: value.role.into(),
            entry: UNWRITABLE_ENTRY.to_owned(),
        }
    }
}

/// The mark of a reported state of `definition` ([`UnwritableOutput`]).
fn unwritable_output(
    definition: &BackendDefinition,
    pattern: &k_rust_backend::rewrite::Pattern,
) -> Option<UnwritableOutput> {
    definition
        .unwritable_value(pattern)
        .as_ref()
        .map(Into::into)
}

/// What marks the states a conversion reports ([`UnwritableOutput`]): the run's definition, or
/// the symbols of it that carry a hook, which a probe's mark carries
/// ([`ProbeMark::hooked_symbols`]) and which mark a state as the definition does.
#[derive(Clone, Copy)]
enum Marking<'a> {
    Definition(&'a BackendDefinition),
    Hooked(&'a HookedSymbols),
}

impl Marking<'_> {
    /// The mark of the reported state `pattern`, or `None` where every value it holds has a
    /// writing in the text's symbols.
    fn of(self, pattern: &k_rust_backend::rewrite::Pattern) -> Option<UnwritableOutput> {
        match self {
            Self::Definition(definition) => unwritable_output(definition, pattern),
            Self::Hooked(hooked) => hooked.unwritable_value(pattern).as_ref().map(Into::into),
        }
    }

    /// The first value with no writing in the text's symbols that one of `values`, the values a
    /// match bound, holds ([`UnwritableOutput`]), or `None` where each has a writing.
    fn of_bound<'t>(self, values: impl IntoIterator<Item = &'t Term>) -> Option<UnwritableOutput> {
        values.into_iter().find_map(|value| {
            self.of(&k_rust_backend::rewrite::Pattern {
                term: value.clone(),
                constraints: Vec::new(),
            })
        })
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct BindingOutput<K = Value> {
    pub variable: K,
    pub value: K,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct TermPairOutput<K = Value> {
    pub left: K,
    pub right: K,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "kind", deny_unknown_fields, rename_all = "kebab-case")]
pub enum EffectOutput {
    UserLog { message: String },
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(
    tag = "kind",
    deny_unknown_fields,
    rename_all = "kebab-case",
    rename_all_fields = "camelCase"
)]
pub enum BuiltinFailureOutput {
    WrongArity {
        hook: String,
        expected: usize,
        actual: usize,
    },
    UnexpectedSort {
        hook: String,
        expected: String,
        actual: String,
    },
    AlternativeSortsDiffer {
        then_sort: String,
        else_sort: String,
    },
    IncompatibleMapSorts {
        left: String,
        right: String,
    },
    InvalidFloatToken {
        hook: String,
        token: String,
    },
    /// The provider of the definition's hook table that serves `hook` failed to evaluate an
    /// application of it (`BuiltinError::HookFailed`); `message` says how, in words for a reader.
    HookFailed {
        hook: String,
        provider: String,
        message: String,
    },
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "kind", deny_unknown_fields, rename_all = "kebab-case")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub enum TranslationFailureOutput<K = Value> {
    /// A term that may denote several elements (`TranslationError::MayDenoteSeveral`). Its wire
    /// name is from when a non-Boolean term conjunction was refused, and is kept.
    #[serde(rename = "non-boolean-and")]
    MayDenoteSeveral {
        term: K,
    },
    PlaceholderOutOfBounds {
        placeholder: usize,
        arguments: usize,
    },
    UnsupportedPredicate {
        predicate: String,
    },
    ParametricSort {
        sort: String,
    },
    SmtLemmaSurplusMappings {
        rule: String,
        terms: Vec<K>,
    },
    SmtLemmaSurplusPredicates {
        rule: String,
        predicates: Vec<K>,
    },
    MissingSmtLemmaVariable {
        rule: String,
        variable: K,
    },
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "kind", deny_unknown_fields, rename_all = "kebab-case")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub enum ConditionIndeterminacyOutput<K = Value> {
    NoSolver,
    ImplicationIndeterminate,
    SmtUnknown {
        reason: String,
    },
    InconsistentPathCondition,
    Untranslatable {
        error: TranslationFailureOutput<K>,
    },
    NonFunctionalBinding,
    /// The equation's result has these variables, spelled as the definition spells them, that
    /// its left-hand side does not bind.
    UnboundResultVariables {
        variables: Vec<String>,
    },
}

/// A variable of an equation that an `UndecidedCondition`'s predicates name: `name` is its
/// spelling there, an escaped backend name (`Eq-hVarY`, or `Eq-hVarY-bapart0` when it was
/// renamed apart), and `definition_name` its name in the definition (`VarY`).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RuleVariableOutput {
    pub name: String,
    #[serde(rename = "definitionName")]
    pub definition_name: String,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum BudgetSubjectOutput {
    Term,
    Predicates,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "kind", deny_unknown_fields, rename_all = "kebab-case")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub enum BackendDiagnosticOutput<K = Value> {
    /// A condition of an attempt of the equation `rule_id` was left undecided for `reason`.
    /// `predicates` are either its instantiated `requires`, and the equation was not used, or,
    /// once the `requires` held, the definedness of the terms its match bound, which the
    /// equation's result carries as constraints (`BackendDiagnostic::UndecidedCondition`).
    /// Each variable of the equation that they name free (one its left-hand side does not
    /// bind) is listed in `rule_variables`. It is reported only for an attempt whose outcome the
    /// simplification kept: the equation applied, or no other equation rewrote the subject and
    /// the simplification's result still holds it. An attempt whose `requires` was refuted, one
    /// that another equation superseded, one whose subject a later part of the same
    /// simplification dropped, and one made while simplifying the condition of an enclosing
    /// attempt that was itself refuted, superseded or dropped report nothing.
    ///
    /// `rule_id` is the equation's compiled id and `origin` the first sentence of its axiom, as
    /// the rule catalog lists it: the first of that entry's `origins`. Axioms that carry neither
    /// a label nor a `UNIQUE_ID` all have the id `UNKNOWN`, so the id alone does not say which
    /// of them the condition belongs to; the origin does, by the sentence's place in the
    /// definition even when the sentence carries no `Source` or `Location`. Omitted only when
    /// the backend has no sentence for the equation.
    UndecidedCondition {
        #[serde(rename = "ruleId")]
        rule_id: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        origin: Option<CompiledRuleOriginOutput>,
        reason: ConditionIndeterminacyOutput<K>,
        predicates: Vec<K>,
        #[serde(rename = "ruleVariables", default)]
        rule_variables: Vec<RuleVariableOutput>,
    },
    UndecidedPredicate {
        predicate: K,
        reason: ConditionIndeterminacyOutput<K>,
    },
    SimplificationBudgetExhausted {
        limit: usize,
        subject: BudgetSubjectOutput,
    },
    /// Simplifying the side conditions of the rule `rule_id` exhausted the budget `limit`, so
    /// they were decided in their unsimplified form. `origin` names the rule as it does for
    /// `UndecidedCondition`: rules whose id is `UNKNOWN` are told apart by it.
    RuleConditionUnsimplified {
        #[serde(rename = "ruleId")]
        rule_id: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        origin: Option<CompiledRuleOriginOutput>,
        limit: usize,
    },
    /// Simplifying the rule's side conditions failed with `failure`, so they were decided in
    /// their unsimplified form, and the rule may be left unapplied because of that failure.
    /// `origin` names the rule as it does for `UndecidedCondition`.
    RuleConditionFailed {
        #[serde(rename = "ruleId")]
        rule_id: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        origin: Option<CompiledRuleOriginOutput>,
        failure: SearchFailureOutput<K>,
    },
    UnsupportedHookUnevaluated {
        hook: String,
        reason: String,
        /// Whether the application has a value beyond a resource bound of the build
        /// (`UnsupportedHookReason::is_resource_bound`); omitted when false.
        #[serde(
            default,
            rename = "resourceBound",
            skip_serializing_if = "std::ops::Not::not"
        )]
        resource_bound: bool,
    },
    /// The initial configuration, which the request did not assume defined, is defined only
    /// where `definedness` holds (`BackendDiagnostic::UndefinedInitialInstances`): its other
    /// instances denote no configuration and have no result.
    UndefinedInitialInstances { definedness: Vec<K> },
    /// The start stopped at `parameter`'s point while its own facts or definedness were
    /// decided, and the stop was withdrawn: no claim rests on it (start-phase, not refuted, the
    /// end keeps the definedness) (`BackendDiagnostic::WithdrawnStartStop`). It answers nothing.
    /// A stop open at several parameters together names them in `parameters` instead, as an
    /// `open-point` failure does ([`OpenPointNames`]): exactly one of the two is present, and
    /// beside `parameters` the stop's kind (`pointsKind`, [`OpenPointsKindOutput`]).
    WithdrawnStartStop {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        parameter: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        parameters: Option<Vec<String>>,
        #[serde(
            default,
            rename = "pointsKind",
            skip_serializing_if = "Option::is_none"
        )]
        points_kind: Option<OpenPointsKindOutput>,
    },
    /// The path read a value of `hook` the definition leaves open, of class `class` (the names
    /// of [`ChosenValueOutput`](super::ChosenValueOutput)): in another model of the definition
    /// that agrees with the request's inputs and k-rust's order of console effects this leaf may
    /// differ or be absent (`BackendDiagnostic::ImplementationChosenValue`). A leaf without one
    /// is, on its own recorded path, a leaf in every such model (under `state-set`, its
    /// configuration and halt, not its depth and trace); a search result or witness without one
    /// is reached in every such model. It is a path fact: it stays on the paths that depend on the
    /// work that found it whatever became of that work (an attempt that did not apply, a refuted
    /// alternative, an undone attempt, a duplicate dropped for the kept state), and it never causes
    /// or prevents a `state-set` merge. Where a halt rests on how many candidates survive
    /// (`stopAtBranch`; with `cutPointRules` or `terminalRules`, a state one of whose candidates is
    /// such a rule) every candidate's marks are on the state's path. A leaf carries all the run's
    /// marks in a run with `maxWork` or `maxBreadth`, and under `state-set` when a leaf of another
    /// halt class may stand for it (a `depth-bound` or other unexplored or undecided leaf, and with
    /// `terminalRules` a `stuck` or `terminal` one) (docs/compatibility.md, "Marks in executions").
    /// `row` is the registry row the mark names (`registry_rows::chosen_row`), omitted for an
    /// `outside-domain` value of a hook the shared row set has no row for, for `rangemap-order`,
    /// which no row reads (kk:t566-rangemap-keys-list-values), for `float-spelling`
    /// (kk:t471-float2string-spelling), and for `json-term`, `json-edge-term` and `json-text`,
    /// which no row reads (kk:t475-json-string-conversions, kk:t805-json-valid-text-edges).
    ImplementationChosenValue {
        hook: String,
        class: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        row: Option<String>,
    },
    /// The path's decisions rest on an evaluation that found a claim of the definition
    /// contradicted by its own equations (`BackendDiagnostic::ContradictedClaim`): a condition
    /// it refuted, a candidate it removed, or the halt. k-rust reads the undefined value as
    /// undefined, the answer without the claim; in a model of the claim the decision at that
    /// input may differ. A path fact, as `implementation-chosen-value` is: it stays on the paths
    /// that depend on the work that found it whatever became of that work, and it never causes
    /// or prevents a `state-set` merge.
    ContradictedClaim(ContradictedClaimOutput<K>),
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "kind", deny_unknown_fields, rename_all = "kebab-case")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub enum SmtFailureOutput<K = Value> {
    Translation {
        error: TranslationFailureOutput<K>,
    },
    /// The query needed an SMT solver, but this build has none.
    Unavailable,
    Unknown {
        reason: String,
    },
    InconsistentGroundTruth,
    /// The solver met an internal error of its own on the query and answered nothing; `reason`
    /// is the solver's text for the error. A defect of the solver, never an undecided query.
    SolverFault {
        reason: String,
    },
    /// The solver rejected the query's script; `message` is the solver's. `translationBlamed`,
    /// present (and `true`) only when it holds, says that the script held no text but what
    /// k-rust's translation wrote itself (no `smt-hook` or `smtlib` text of the definition, no
    /// user prelude), so the rejection is a defect of k-rust; without it the definition's or
    /// the user's SMT text may be at fault. A debug build panics on a blamed rejection instead.
    MalformedScript {
        message: String,
        #[serde(
            default,
            rename = "translationBlamed",
            skip_serializing_if = "std::ops::Not::not"
        )]
        translation_blamed: bool,
    },
    MissingModel,
    MissingModelValue {
        variable: K,
    },
    InvalidModelValue {
        variable: K,
        value: String,
    },
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "kind", deny_unknown_fields, rename_all = "kebab-case")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub enum SatisfiabilityOutput<K = Value> {
    Sat,
    Unsat,
    Unknown { reason: String },
    Error { error: SmtFailureOutput<K> },
}

/// Where an `open-point` stop stands when it is not a step's (`SearchFailureOutput::OpenPoint`'s
/// `at`): wire `"end"`. A step's stop carries no `at`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum OpenPointAtOutput {
    End,
}

/// How a stop open at several points rests on them, as the wire writes it beside their names
/// (`pointsKind`, `open-points-kind`; `k_rust_backend::open_point::OpenPointsKind`):
///
/// - `alternatives`: a reading of any one of the points suffices;
/// - `joint`: the step needs a reading of every one;
/// - `conditional`: the step needs a reading of some outright and of each other one only where a
///   point it bears under takes another reading than a named one. Which point bears under which,
///   and the reading named, is a fixed relation of the registry, not of the stop
///   (`k_rust_backend::open_point::OpenPoints::conditions`); the stop's text states it.
///
/// A stop at one point writes none: it is none of the three. A stop at several always writes one,
/// so a reader of the list never has to guess, and never takes a joint or conditional stop for
/// alternatives.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum OpenPointsKindOutput {
    Alternatives,
    Joint,
    Conditional,
}

impl OpenPointsKindOutput {
    /// The kind of `points`, `None` at one point.
    pub fn of(points: k_rust_backend::open_point::OpenPoints) -> Option<Self> {
        use k_rust_backend::open_point::OpenPointsKind;
        points.kind().map(|kind| match kind {
            OpenPointsKind::Alternatives => Self::Alternatives,
            OpenPointsKind::Joint => Self::Joint,
            OpenPointsKind::Conditional => Self::Conditional,
        })
    }

    /// The JSON member `open-points-kind` that the RPC writes beside `open-points` at a stop at
    /// several `points`; `None` at one point, where `open-point` stands alone.
    pub fn member(points: k_rust_backend::open_point::OpenPoints) -> Option<(&'static str, Value)> {
        Self::of(points).map(|kind| ("open-points-kind", Value::String(kind.name().to_owned())))
    }

    /// The wire name of the kind (`alternatives`, `joint`, `conditional`).
    pub fn name(self) -> &'static str {
        match self {
            Self::Alternatives => "alternatives",
            Self::Joint => "joint",
            Self::Conditional => "conditional",
        }
    }

    /// Whether `kind` is written as a stop at `names` writes it: absent at one point, present
    /// at several.
    ///
    /// # Errors
    /// Why `kind` is no writing of the stop's kind beside `names`.
    pub fn check(names: &OpenPointNames, kind: Option<Self>, kind_key: &str) -> Result<(), String> {
        match (names, kind) {
            (OpenPointNames::One(_), None) | (OpenPointNames::Several(_), Some(_)) => Ok(()),
            (OpenPointNames::One(_), Some(kind)) => Err(format!(
                "`{kind_key}` is `{}` at one point: a stop at one point has no kind",
                kind.name()
            )),
            (OpenPointNames::Several(_), None) => Err(format!(
                "a stop at several points has no `{kind_key}`: whether it is alternatives, \
                 joint or conditional is unsaid"
            )),
        }
    }
}

impl OpenPointAtOutput {
    /// The wire marker of `at`: `Some(End)` at an end, `None` at a step.
    pub fn of(at: k_rust_backend::rewrite::OpenPointAt) -> Option<Self> {
        match at {
            k_rust_backend::rewrite::OpenPointAt::End => Some(Self::End),
            k_rust_backend::rewrite::OpenPointAt::Step => None,
        }
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(
    tag = "kind",
    deny_unknown_fields,
    rename_all = "kebab-case",
    rename_all_fields = "camelCase"
)]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
// The derived (de)serialiser is `Self::serialize` / `Self::deserialize`; the trait impls below
// read through it and then refuse an `open-point` failure that names no set of points.
#[serde(remote = "Self")]
pub enum SearchFailureOutput<K = Value> {
    /// A definition condition has no solver-faithful definedness form.
    UnstatedDefinedness {
        reason: String,
    },
    StackExhausted,
    /// A macro or alias survived preprocessing, so the state is not executable.
    SurvivingMacroOrAlias {
        symbol: String,
    },
    Builtin {
        error: BuiltinFailureOutput,
    },
    ConflictingResults {
        rules: Vec<String>,
    },
    /// A rule's satisfiability or validity query could not be decided.
    /// `Unavailable` means the build has no solver for that query.
    Smt {
        #[serde(skip_serializing_if = "Option::is_none")]
        rule: Option<String>,
        error: SmtFailureOutput<K>,
    },
    /// A standalone predicate query could not be decided.
    /// `Unavailable` means the build has no solver for that query.
    SmtPredicate {
        predicate: K,
        error: SmtFailureOutput<K>,
    },
    InconsistentGroundTruth {
        #[serde(skip_serializing_if = "Option::is_none")]
        rule: Option<String>,
    },
    IterationLimit {
        limit: usize,
        term: Option<K>,
    },
    PredicateIterationLimit {
        limit: usize,
        predicate: Option<K>,
    },
    /// The evaluation of `term` reached it again after `steps` equation steps that are each a
    /// function of the term they rewrite, so it repeats them without end: the term has no
    /// normal form.
    EvaluationCycle {
        steps: usize,
        term: K,
    },
    InvalidBuiltinResultSymbol {
        hook: String,
        symbol: String,
    },
    UnsupportedHook {
        hook: String,
        reason: String,
        /// As in `BackendDiagnosticOutput::UnsupportedHookUnevaluated`; omitted when false.
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        resource_bound: bool,
        term: K,
    },
    /// Matching a rule left-hand side left an unsupported unification remainder.
    /// This does not itself report a solver query; a prior undecided equation can still be relevant.
    Match {
        rule: String,
        bindings: Vec<BindingOutput<K>>,
        remainder: Vec<TermPairOutput<K>>,
    },
    /// Matching a rule's left-hand side met a free constructor `constructor` against an
    /// application of `head`, a function or an `anywhere{}()` symbol at which no equation
    /// applies, which no sentence states apart from it (ruling a8 on rigid heads,
    /// `matching::MissingFact::Apartness`); `entry` names what governs the head's value there
    /// (`term::head::UnvaluedHead::entry`).
    UnstatedApartness {
        rule: String,
        head: String,
        constructor: String,
        entry: String,
    },
    /// A rule's right-hand side needs variables that matching did not bind.
    /// This does not report a missing solver.
    Instantiation {
        rule: String,
        missing_variables: Vec<K>,
    },
    /// A rule's `requires` could not be decided because this build has no SMT solver.
    /// A solver-enabled build would attempt to decide or branch on this condition.
    Requires {
        rule: String,
        predicates: Vec<K>,
    },
    /// No longer emitted; retained so older concreteness-check outputs still deserialize.
    Concreteness {
        rule: String,
        variable: K,
    },
    /// A priority group's remaining path could not be classified as satisfiable or unsatisfiable.
    /// An `Error` containing `Unavailable` means this build has no solver for that query.
    Remainder {
        rules: Vec<String>,
        predicates: Vec<K>,
        satisfiability: SatisfiabilityOutput<K>,
    },
    /// The run stopped at a step depending on `parameter`, a parameter of KCore's registry
    /// (`k_rust_backend::open_point::PARAMETERS`), taking no reading of it: in strict mode, or at
    /// an undecided parameter or one default mode does not yet take, so the step gives no
    /// successors, and what lies past it may or may not differ between the readings: `rule` is
    /// the rule whose attempt stopped there, if a rule's did, and `term` the term the step
    /// depends on, where the failure carries it. Not a solver query.
    ///
    /// A stop open at several parameters names them in `parameters`, in the set's dependency
    /// order, and has no `parameter`; a stop at one has `parameter` alone ([`OpenPointNames`]).
    /// Exactly one of the two is present. A stop at several says in `points_kind`
    /// (`pointsKind`) how it rests on them ([`OpenPointsKindOutput`]): alternatives (a reading
    /// of any one suffices), joint (the step needs every one) or conditional (some only under
    /// some readings of another); present exactly where `parameters` is.
    ///
    /// `at` is `end` where the stop stands at an end rather than a step
    /// (`k_rust_backend::rewrite::OpenPointAt::End`): the state was reached and is reported, a
    /// final or bound leaf, a terminal, cut-point or branch leaf, or a search's result, bound
    /// entry or witness, and only its claim to be reached rests on the parameters (the count its
    /// path owes); nothing after it is withheld. Absent at a step, so a step's stop serializes as
    /// it did before the field.
    OpenPoint {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        parameter: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        parameters: Option<Vec<String>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        points_kind: Option<OpenPointsKindOutput>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        rule: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        term: Option<K>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        at: Option<OpenPointAtOutput>,
    },
    /// The run stopped at `term`, a ground application whose `owise` equation's written premise
    /// is undecided there (an equation the premise waits on, or the premise itself, is neither
    /// shown to apply nor refuted), taking no reading of it. Not a solver query.
    UndecidedPremise {
        term: K,
    },
}

/// The names of the points a stop is open at, as the wire writes them
/// (`k_rust_backend::open_point::OpenPoints`). A stop at one point writes that parameter's name
/// under the key a stop has always used, so every one-point output is as before; a stop open at
/// several points together writes the list of their names, in the set's dependency order (a
/// point after one it bears under, the registry's row order the tie-break, `OpenPoints::iter`),
/// under the plural key instead, since such a stop is at no one of them and a reader of the
/// one-point key must not take one of them for it. Beside a list the wire writes how the stop
/// rests on its points ([`OpenPointsKindOutput`]), which these names do not carry.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OpenPointNames {
    One(String),
    Several(Vec<String>),
}

impl OpenPointNames {
    /// The names of `points`.
    pub fn of(points: k_rust_backend::open_point::OpenPoints) -> Self {
        match points.single() {
            Some(point) => Self::One(point.parameter_name().to_owned()),
            None => Self::Several(
                points
                    .iter()
                    .map(|point| point.parameter_name().to_owned())
                    .collect(),
            ),
        }
    }

    /// The one-point field and the several-points field of an object that carries the names:
    /// exactly one of them is present.
    pub fn fields(self) -> (Option<String>, Option<Vec<String>>) {
        match self {
            Self::One(name) => (Some(name), None),
            Self::Several(names) => (None, Some(names)),
        }
    }

    /// The names an object read from the wire carries in its one-point field `one` and its
    /// several-points field `several`, or none where it carries neither. A stop's set is written
    /// one way only: one point under `one`, several (at least two) under `several`. So an object
    /// with both fields, or with `several` naming fewer than two points (no set at all, or a set
    /// of one written as if it were several), is no writing of a set and is refused, naming why.
    ///
    /// # Errors
    /// The reason the two fields are no writing of a set.
    pub fn from_fields(
        one: Option<&String>,
        several: Option<&Vec<String>>,
        (one_key, several_key): (&str, &str),
    ) -> Result<Option<Self>, String> {
        match (one, several) {
            (None, None) => Ok(None),
            (Some(name), None) => Ok(Some(Self::One(name.clone()))),
            (None, Some(names)) if names.len() >= 2 => Ok(Some(Self::Several(names.clone()))),
            (None, Some(names)) => Err(format!(
                "`{several_key}` names {} point(s): a stop at one point is written under \
                 `{one_key}`, and `{several_key}` lists at least two",
                names.len()
            )),
            (Some(_), Some(_)) => Err(format!(
                "both `{one_key}` and `{several_key}` are present: a stop is at one point or at \
                 several, and names them under exactly one of the two"
            )),
        }
    }

    /// The names an object's one-point field `one` and several-points field `several` carry, in
    /// the order written ([`Self::of`]'s).
    pub fn read<'a>(one: Option<&'a String>, several: Option<&'a Vec<String>>) -> Vec<&'a str> {
        one.into_iter()
            .chain(several.into_iter().flatten())
            .map(String::as_str)
            .collect()
    }

    /// The key and value of a JSON member that carries the names: `one` with the name as a
    /// string for one point, `several` with the names as an array for several.
    pub fn member<'k>(&self, one: &'k str, several: &'k str) -> (&'k str, Value) {
        match self {
            Self::One(name) => (one, Value::String(name.clone())),
            Self::Several(names) => (
                several,
                Value::Array(names.iter().cloned().map(Value::String).collect()),
            ),
        }
    }
}

impl<K: Serialize> Serialize for SearchFailureOutput<K> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        Self::serialize(self, serializer)
    }
}

/// An `open-point` failure is read only with exactly one of `parameter` and `parameters`
/// ([`OpenPointNames::from_fields`]): with neither it names no point it stopped at, with both it
/// would be at one point and at several.
impl<'de, K: Deserialize<'de>> Deserialize<'de> for SearchFailureOutput<K> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let failure = Self::deserialize(deserializer)?;
        if let Self::OpenPoint {
            parameter,
            parameters,
            points_kind,
            ..
        } = &failure
        {
            const KEYS: (&str, &str) = ("parameter", "parameters");
            match OpenPointNames::from_fields(parameter.as_ref(), parameters.as_ref(), KEYS) {
                Ok(Some(names)) => {
                    if let Err(reason) =
                        OpenPointsKindOutput::check(&names, *points_kind, "pointsKind")
                    {
                        return Err(serde::de::Error::custom(format!(
                            "an open-point failure is no writing of a stop's kind: {reason}"
                        )));
                    }
                }
                Ok(None) => {
                    return Err(serde::de::Error::custom(
                        "an open-point failure has neither `parameter` nor `parameters`: it \
                         names no point it stopped at",
                    ));
                }
                Err(reason) => {
                    return Err(serde::de::Error::custom(format!(
                        "an open-point failure is no writing of a set of points: {reason}"
                    )));
                }
            }
        }
        Ok(failure)
    }
}

impl<K> SearchFailureOutput<K> {
    /// Whether the stopped step needed an SMT solver that this build lacks.
    ///
    /// This is sufficient, not necessary, for a solver-enabled build to decide the path:
    /// without a solver, an undecided equation condition may leave a function unevaluated,
    /// which can later surface as `Match` instead.
    pub fn solver_unavailable(&self) -> bool {
        matches!(
            self,
            Self::Requires { .. }
                | Self::Smt {
                    error: SmtFailureOutput::Unavailable,
                    ..
                }
                | Self::SmtPredicate {
                    error: SmtFailureOutput::Unavailable,
                    ..
                }
                | Self::Remainder {
                    satisfiability: SatisfiabilityOutput::Error {
                        error: SmtFailureOutput::Unavailable,
                    },
                    ..
                }
        )
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "kind", deny_unknown_fields, rename_all = "kebab-case")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub enum IncompleteSearchOutput<K = Value> {
    ResultBound,
    /// A state the depth bound stopped, the user's limit. `open` is the open point a strict
    /// search stopped the claim of the term the state reached at (the count of
    /// kk:t400-ctor-functional its path owes), absent where it rests on none open; the entry
    /// stays the user's limit either way (ruling a8, 2026-12-02).
    DepthBound {
        state: SearchStateOutput<K>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        open: Option<SearchFailureOutput<K>>,
    },
    /// The frontier a breadth bound left unexplored; `open` lists, by index in `states`, the
    /// states whose term's claim a strict search stopped at an open point, as for `DepthBound`.
    BreadthBound {
        states: Vec<SearchStateOutput<K>>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        open: Vec<(usize, SearchFailureOutput<K>)>,
    },
    Indeterminate {
        state: SearchStateOutput<K>,
        reason: SearchFailureOutput<K>,
    },
    Cancelled {
        state: SearchStateOutput<K>,
    },
    Simplification {
        state: SearchStateOutput<K>,
        error: SearchFailureOutput<K>,
    },
    Match {
        state: SearchStateOutput<K>,
        bindings: Vec<BindingOutput<K>>,
        remainder: Vec<TermPairOutput<K>>,
    },
    /// The target's match placed a list pattern with two or more parts on the state's list and
    /// stopped at `bound` placements tried, so some of its ways are not known; the ways it
    /// decided are matches of their own.
    PlacementBound {
        state: SearchStateOutput<K>,
        bound: usize,
    },
    Smt {
        state: SearchStateOutput<K>,
        error: SmtFailureOutput<K>,
    },
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum TransitionClassOutput {
    Rewrite,
    Remainder,
    /// Reserved for a circularity or trusted claim applied inside an observable proof.
    /// No operation emits this class yet.
    Claim,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum EvaluationClassOutput {
    FunctionEquation,
    Simplification,
    Builtin,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum UncommittedReasonOutput {
    RolledBack,
}

/// One observation event of a branch.
///
/// A `transition` event names, by `id`, an element of the branch it is reported on that the rule
/// filter admits, in branch order. An `evaluation` event records an equation, simplification, or builtin application that
/// normalized a state of the branch; `anchor` is the number of branch entries that precede it, so
/// the normalized state is the one reached by the first `anchor` transitions. Evaluation events
/// are diagnostics whose presence, multiplicity, and order depend on the simplifier's strategy
/// (`k_rust_backend::transition::EvaluationObservation`).
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(
    tag = "kind",
    deny_unknown_fields,
    rename_all = "kebab-case",
    rename_all_fields = "camelCase"
)]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub enum ObservationEventOutput<K = Value> {
    Transition {
        id: TransitionIdOutput,
        class: TransitionClassOutput,
        #[serde(skip_serializing_if = "Option::is_none")]
        rule_label: Option<String>,
        bindings: Vec<BindingOutput<K>>,
        introduced_predicates: Vec<K>,
        before: K,
        after: K,
        /// Attributes the leaf's committed effects to this observed transition.
        effects: Vec<EffectOutput>,
        /// The mark of `before` where it holds a value with no writing in the text's symbols
        /// ([`UnwritableOutput`]): `before` is then not the state's writing. Omitted otherwise.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        before_unwritable: Option<UnwritableOutput>,
        /// As `before_unwritable`, of `after`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        after_unwritable: Option<UnwritableOutput>,
    },
    Evaluation {
        rule: String,
        class: EvaluationClassOutput,
        #[serde(skip_serializing_if = "Option::is_none")]
        rule_label: Option<String>,
        anchor: usize,
        before: K,
        after: K,
        effects: Vec<EffectOutput>,
        /// As the transition's `before_unwritable`, of `before`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        before_unwritable: Option<UnwritableOutput>,
        /// As the transition's `after_unwritable`, of `after`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        after_unwritable: Option<UnwritableOutput>,
    },
    Uncommitted {
        id: TransitionIdOutput,
        #[serde(skip_serializing_if = "Option::is_none")]
        rule_label: Option<String>,
        /// Effects attempted by this rolled-back transition; no leaf commits them.
        effects: Vec<EffectOutput>,
        reason: UncommittedReasonOutput,
    },
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct SearchResponse<K = Value> {
    pub schema_version: u32,
    pub modality: ResultModalityOutput,
    pub states: Vec<SearchStateOutput<K>>,
    pub effects: Vec<EffectOutput>,
    pub incomplete: Vec<IncompleteSearchOutput<K>>,
    /// Every initial state had no instance before any step (its constraints, a fact of its
    /// knowledge or its term's definedness refuted), so the search started from no
    /// configuration; omitted when false.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub initial_bottom: bool,
    /// Every distinct value the definition leaves open that the search read, in first-read order
    /// (as for [`ExecutionResult::implementation_chosen_values`](super::ExecutionResult)); absent
    /// when empty. When absent, every model of the definition that agrees with the request's
    /// inputs and k-rust's order of console effects gives the same results, entries and end
    /// (docs/compatibility.md, "Marks in executions").
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub implementation_chosen_values: Vec<super::ChosenValueOutput>,
    /// Every distinct contradicted claim the search, and the load of its definition, observed,
    /// in first-observed order, as for
    /// [`ExecutionResult::contradicted_claims`](super::ExecutionResult); absent when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub contradicted_claims: Vec<ContradictedClaimOutput<K>>,
    /// Every distinct `Bytes` result the memory allowance refused in the search or in the load of
    /// its definition, as for [`ExecutionResult::allowance_refusals`](super::ExecutionResult);
    /// absent when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub allowance_refusals: Vec<super::UnevaluatedHookOutput>,
    /// Every other distinct application left unevaluated as an unsupported hook, as for
    /// [`ExecutionResult::unsupported_hooks`](super::ExecutionResult); absent when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsupported_hooks: Vec<super::UnevaluatedHookOutput>,
    /// Every distinct short-circuit reading the search, and the load of its definition, noted,
    /// as for [`ExecutionResult::short_circuit_readings`](super::ExecutionResult); absent when
    /// empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub short_circuit_readings: Vec<ShortCircuitReadingOutput<K>>,
    /// Every reading of an open parameter the search took ([`ReadingOutput`]), on a reported
    /// path or not, the work that decided whether further results may exist included: the
    /// search's end holds under them. Absent when none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub readings: Vec<ReadingOutput>,
    /// The distinct values among `readings` that krust picks for itself at a row whose choice
    /// gives `rest` ([`PickOutput`]), each `{row, pick}`; `readings` lists them too. Absent when
    /// none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub picks: Vec<PickOutput>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct PathSearchResponse<K = Value> {
    pub schema_version: u32,
    pub modality: ResultModalityOutput,
    pub witnesses: Vec<PathWitnessOutput<K>>,
    pub effects: Vec<EffectOutput>,
    pub incomplete: Vec<IncompleteSearchOutput<K>>,
    /// As [`SearchResponse::initial_bottom`]; omitted when false.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub initial_bottom: bool,
    /// As [`SearchResponse::implementation_chosen_values`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub implementation_chosen_values: Vec<super::ChosenValueOutput>,
    /// As [`SearchResponse::contradicted_claims`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub contradicted_claims: Vec<ContradictedClaimOutput<K>>,
    /// As [`SearchResponse::allowance_refusals`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub allowance_refusals: Vec<super::UnevaluatedHookOutput>,
    /// As [`SearchResponse::unsupported_hooks`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsupported_hooks: Vec<super::UnevaluatedHookOutput>,
    /// As [`SearchResponse::short_circuit_readings`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub short_circuit_readings: Vec<ShortCircuitReadingOutput<K>>,
    /// Every reading of an open parameter the search took ([`ReadingOutput`]), on a reported
    /// path or not, the work that decided whether further results may exist included: the
    /// search's end holds under them. Absent when none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub readings: Vec<ReadingOutput>,
    /// The distinct values among `readings` that krust picks for itself at a row whose choice
    /// gives `rest` ([`PickOutput`]), each `{row, pick}`; `readings` lists them too. Absent when
    /// none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub picks: Vec<PickOutput>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct SearchMatchOutput<K = Value> {
    pub bindings: Vec<BindingOutput<K>>,
    /// With `bindings`, the condition under which an instance of `state` is an instance of the
    /// target, followed by the facts of `state`'s knowledge (the definedness of its term and of
    /// its constraints' atoms) that the match left undecided.
    pub constraints: Vec<K>,
    pub state: SearchStateOutput<K>,
    /// The backend diagnostics of matching `state` against the target pattern, apart from the
    /// state's own path diagnostics (`state.diagnostics`); omitted when the match emitted none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub diagnostics: Vec<BackendDiagnosticOutput<K>>,
    /// The readings of open parameters the match took (a default-mode search evaluating an
    /// equation that holds a machine-integer literal its width cannot hold,
    /// [`ReadingOutput`]), apart from the state's own; omitted when none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub readings: Vec<ReadingOutput>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct PatternSearchResponse<K = Value> {
    pub schema_version: u32,
    pub modality: ResultModalityOutput,
    pub matches: Vec<SearchMatchOutput<K>>,
    pub effects: Vec<EffectOutput>,
    pub incomplete: Vec<IncompleteSearchOutput<K>>,
    /// As [`SearchResponse::initial_bottom`]; omitted when false.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub initial_bottom: bool,
    /// As [`SearchResponse::implementation_chosen_values`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub implementation_chosen_values: Vec<super::ChosenValueOutput>,
    /// As [`SearchResponse::contradicted_claims`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub contradicted_claims: Vec<ContradictedClaimOutput<K>>,
    /// As [`SearchResponse::allowance_refusals`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub allowance_refusals: Vec<super::UnevaluatedHookOutput>,
    /// As [`SearchResponse::unsupported_hooks`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsupported_hooks: Vec<super::UnevaluatedHookOutput>,
    /// As [`SearchResponse::short_circuit_readings`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub short_circuit_readings: Vec<ShortCircuitReadingOutput<K>>,
    /// Every reading of an open parameter the search took ([`ReadingOutput`]), on a reported
    /// path or not, the work that decided whether further results may exist included: the
    /// search's end holds under them. Absent when none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub readings: Vec<ReadingOutput>,
    /// The distinct values among `readings` that krust picks for itself at a row whose choice
    /// gives `rest` ([`PickOutput`]), each `{row, pick}`; `readings` lists them too. Absent when
    /// none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub picks: Vec<PickOutput>,
}

/// One target's outcome from [`super::Backend::search_patterns_kore`], with its isolated
/// undecided solver query count (`smt_unknowns`).
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct SearchPatternItem<K = Value> {
    pub response: PatternSearchResponse<K>,
    #[serde(default, skip_serializing_if = "super::is_zero")]
    pub smt_unknowns: usize,
}

/// Response from [`super::Backend::search_patterns_kore`]: one [`SearchPatternItem`] per
/// requested target in input order.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct SearchPatternsResult<K = Value> {
    pub results: Vec<SearchPatternItem<K>>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct PathSearchMatchOutput<K = Value> {
    pub bindings: Vec<BindingOutput<K>>,
    /// With `bindings`, the condition under which an instance of `witness` is an instance of the
    /// target, followed by the facts of `witness`'s knowledge (the definedness of its term and of
    /// its constraints' atoms) that the match left undecided.
    pub constraints: Vec<K>,
    pub witness: PathWitnessOutput<K>,
    /// The backend diagnostics of matching `witness` against the target pattern, apart from the
    /// witness path's own (`witness.diagnostics`); omitted when the match emitted none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub diagnostics: Vec<BackendDiagnosticOutput<K>>,
    /// The readings of open parameters the match took, apart from the witness's own
    /// ([`SearchMatchOutput::readings`]); omitted when none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub readings: Vec<ReadingOutput>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct PathPatternSearchResponse<K = Value> {
    pub schema_version: u32,
    pub modality: ResultModalityOutput,
    pub matches: Vec<PathSearchMatchOutput<K>>,
    pub effects: Vec<EffectOutput>,
    pub incomplete: Vec<IncompleteSearchOutput<K>>,
    /// As [`SearchResponse::initial_bottom`]; omitted when false.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub initial_bottom: bool,
    /// As [`SearchResponse::implementation_chosen_values`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub implementation_chosen_values: Vec<super::ChosenValueOutput>,
    /// As [`SearchResponse::contradicted_claims`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub contradicted_claims: Vec<ContradictedClaimOutput<K>>,
    /// As [`SearchResponse::allowance_refusals`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub allowance_refusals: Vec<super::UnevaluatedHookOutput>,
    /// As [`SearchResponse::unsupported_hooks`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsupported_hooks: Vec<super::UnevaluatedHookOutput>,
    /// As [`SearchResponse::short_circuit_readings`]; omitted when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub short_circuit_readings: Vec<ShortCircuitReadingOutput<K>>,
    /// Every reading of an open parameter the search took ([`ReadingOutput`]), on a reported
    /// path or not, the work that decided whether further results may exist included: the
    /// search's end holds under them. Absent when none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub readings: Vec<ReadingOutput>,
    /// The distinct values among `readings` that krust picks for itself at a row whose choice
    /// gives `rest` ([`PickOutput`]), each `{row, pick}`; `readings` lists them too. Absent when
    /// none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub picks: Vec<PickOutput>,
}

pub(super) trait WireKore: Sized {
    fn from_source<'a, S: k_rust_kore::kore::node::PatternSource<'a>>(
        source: S,
    ) -> Result<Self, BackendError>;

    /// Whether this form writes JSON, so that the measured JSON node and byte counts count it.
    #[cfg(feature = "measure")]
    const WRITES_JSON: bool;

    #[cfg(feature = "measure")]
    fn encoded_len(&self) -> Option<usize>;
}

impl WireKore for Box<RawValue> {
    fn from_source<'a, S: k_rust_kore::kore::node::PatternSource<'a>>(
        source: S,
    ) -> Result<Self, BackendError> {
        RawValue::from_string(kore_json::source_to_string(source))
            .map_err(|error| BackendError::new(format!("could not encode KORE JSON: {error}")))
    }

    #[cfg(feature = "measure")]
    const WRITES_JSON: bool = true;

    #[cfg(feature = "measure")]
    fn encoded_len(&self) -> Option<usize> {
        Some(self.get().len())
    }
}

/// A result's KORE as a pattern, built from the operation's terms with an explicit stack inside
/// the operation; its holder clones, compares, drops and prints it with explicit stacks, and it
/// serializes to the KORE JSON a [`Value`] holds, so an output serializes alike with either.
/// No JSON is written, so the measured JSON node and byte counts have nothing to add.
impl WireKore for KorePattern {
    fn from_source<'a, S: k_rust_kore::kore::node::PatternSource<'a>>(
        source: S,
    ) -> Result<Self, BackendError> {
        Ok(k_rust_kore::kore::node::materialize(source))
    }

    #[cfg(feature = "measure")]
    const WRITES_JSON: bool = false;

    #[cfg(feature = "measure")]
    fn encoded_len(&self) -> Option<usize> {
        None
    }
}

/// The form a result holds a leaf's state in, beside the form `K` of its other KORE: `K` itself,
/// the state's pattern, or a form that keeps the state without building its pattern
/// ([`super::LeafState`]).
pub(super) trait WireState<K>: Sized {
    /// The state `pattern` of a leaf.
    fn of_leaf(pattern: k_rust_backend::rewrite::Pattern) -> Result<Self, BackendError>;
}

impl<K: WireKore> WireState<K> for K {
    fn of_leaf(pattern: k_rust_backend::rewrite::Pattern) -> Result<Self, BackendError> {
        encode_constrained(&pattern)
    }
}

/// A state without constraints is held; one with constraints is its pattern, built here, inside
/// the operation, as a `K` state is.
impl WireState<KorePattern> for super::LeafState {
    fn of_leaf(pattern: k_rust_backend::rewrite::Pattern) -> Result<Self, BackendError> {
        match externalize::HeldState::hold(pattern) {
            Ok(held) => Ok(Self::Held(held)),
            Err(pattern) => encode_constrained(&pattern).map(Self::Kore),
        }
    }
}

fn encode_pattern_source<'a, S: k_rust_kore::kore::node::PatternSource<'a>, K: WireKore>(
    source: S,
) -> Result<K, BackendError> {
    let value = K::from_source(source.clone())?;
    #[cfg(feature = "measure")]
    if K::WRITES_JSON && measure::output_counting_enabled() {
        let (nodes, distinct) = k_rust_kore::kore::node::measure_nodes(source);
        measure::add(Counter::ObservationJsonNodesWritten, nodes);
        measure::add(Counter::ObservationJsonDistinctNodes, distinct);
        if let Some(bytes) = value.encoded_len() {
            measure::add(Counter::ObservationJsonBytesWritten, bytes as u64);
        }
    }
    #[cfg(not(feature = "measure"))]
    let _ = source;
    Ok(value)
}

fn encode_term<K: WireKore>(term: &Term) -> Result<K, BackendError> {
    encode_pattern_source(externalize::External::Term(term))
}

fn encode_variable<K: WireKore>(
    variable: &k_rust_backend::term::Variable,
) -> Result<K, BackendError> {
    encode_term(&Term::variable(variable.clone()))
}

fn encode_predicate<K: WireKore>(
    predicate: &k_rust_backend::rule::Predicate,
    result_sort: &Sort,
) -> Result<K, BackendError> {
    let printable = externalize::Printable::predicate(predicate);
    encode_pattern_source(externalize::External::Predicate {
        predicate: printable.source(),
        sort: externalize::ResultSort::Given(result_sort),
        preserve_terms: false,
    })
}

fn encode_constrained<K: WireKore>(
    pattern: &k_rust_backend::rewrite::Pattern,
) -> Result<K, BackendError> {
    let printable = externalize::Printable::pattern(pattern);
    encode_pattern_source(externalize::External::Constrained(printable.source()))
}

fn bindings_output<K: WireKore>(
    bindings: Substitution,
) -> Result<Vec<BindingOutput<K>>, BackendError> {
    bindings
        .into_iter()
        .map(|(variable, value)| {
            Ok(BindingOutput {
                variable: encode_variable(&variable)?,
                value: encode_term(&value)?,
            })
        })
        .collect()
}

fn term_pairs_output<K: WireKore>(
    pairs: Vec<(Term, Term)>,
) -> Result<Vec<TermPairOutput<K>>, BackendError> {
    pairs
        .into_iter()
        .map(|(left, right)| {
            Ok(TermPairOutput {
                left: encode_term(&left)?,
                right: encode_term(&right)?,
            })
        })
        .collect()
}

fn predicates_output<K: WireKore>(
    predicates: Vec<k_rust_backend::rule::Predicate>,
    result_sort: &Sort,
) -> Result<Vec<K>, BackendError> {
    predicates
        .iter()
        .map(|predicate| encode_predicate(predicate, result_sort))
        .collect()
}

fn effect_output(effect: BuiltinEffect) -> EffectOutput {
    match effect {
        BuiltinEffect::UserLog(message) => EffectOutput::UserLog { message },
    }
}

fn effects_output(effects: Vec<BuiltinEffect>) -> Vec<EffectOutput> {
    effects.into_iter().map(effect_output).collect()
}

fn transition_id_output(id: TransitionId) -> TransitionIdOutput {
    TransitionIdOutput {
        rule: id.rule,
        target: id.target.to_string(),
    }
}

fn transition_class_output(class: TransitionClass) -> TransitionClassOutput {
    match class {
        TransitionClass::Rewrite => TransitionClassOutput::Rewrite,
        TransitionClass::Remainder => TransitionClassOutput::Remainder,
        TransitionClass::Claim => TransitionClassOutput::Claim,
    }
}

fn evaluation_class_output(class: EvaluationClass) -> EvaluationClassOutput {
    match class {
        EvaluationClass::FunctionEquation => EvaluationClassOutput::FunctionEquation,
        EvaluationClass::Simplification => EvaluationClassOutput::Simplification,
        EvaluationClass::Builtin => EvaluationClassOutput::Builtin,
    }
}

fn transition_observation_output<K: WireKore>(
    marking: Marking<'_>,
    observation: TransitionObservation,
) -> Result<ObservationEventOutput<K>, BackendError> {
    let result_sort = observation.after.term.sort();
    Ok(ObservationEventOutput::Transition {
        id: transition_id_output(observation.id),
        class: transition_class_output(observation.class),
        rule_label: observation.rule_label,
        bindings: bindings_output(observation.bindings)?,
        introduced_predicates: predicates_output(observation.introduced_predicates, &result_sort)?,
        before: encode_constrained(&observation.before)?,
        after: encode_constrained(&observation.after)?,
        effects: effects_output(observation.effects),
        before_unwritable: marking.of(&observation.before),
        after_unwritable: marking.of(&observation.after),
    })
}

fn evaluation_observation_output<K: WireKore>(
    marking: Marking<'_>,
    observation: EvaluationObservation,
) -> Result<ObservationEventOutput<K>, BackendError> {
    Ok(ObservationEventOutput::Evaluation {
        rule: observation.rule,
        class: evaluation_class_output(observation.class),
        rule_label: observation.rule_label,
        anchor: observation.anchor,
        before: encode_constrained(&observation.before)?,
        after: encode_constrained(&observation.after)?,
        effects: effects_output(observation.effects),
        before_unwritable: marking.of(&observation.before),
        after_unwritable: marking.of(&observation.after),
    })
}

fn uncommitted_observation_output<K: WireKore>(
    observation: UncommittedObservation,
) -> ObservationEventOutput<K> {
    ObservationEventOutput::Uncommitted {
        id: transition_id_output(observation.id),
        rule_label: observation.rule_label,
        effects: effects_output(observation.effects),
        reason: match observation.reason {
            UncommittedReason::RolledBack => UncommittedReasonOutput::RolledBack,
        },
    }
}

/// The wire form of an observation event, its `before` and `after` states marked by `marking`
/// ([`UnwritableOutput`]).
fn observation_event_output<K: WireKore>(
    marking: Marking<'_>,
    event: ObservationEvent,
) -> Result<ObservationEventOutput<K>, BackendError> {
    match event {
        ObservationEvent::Transition(observation) => {
            transition_observation_output(marking, observation)
        }
        ObservationEvent::Evaluation(observation) => {
            evaluation_observation_output(marking, observation)
        }
        ObservationEvent::Uncommitted(observation) => {
            Ok(uncommitted_observation_output(observation))
        }
    }
}

fn observations_output<K: WireKore>(
    marking: Marking<'_>,
    observations: Vec<ObservationEvent>,
) -> Result<Vec<ObservationEventOutput<K>>, BackendError> {
    observations
        .into_iter()
        .map(|event| observation_event_output(marking, event))
        .collect()
}

/// The output of a state a search reports, as a final, a match's state or an incomplete entry's
/// state, marked where it holds a value with no writing ([`UnwritableOutput`]).
fn search_state_output<K: WireKore>(
    definition: &BackendDefinition,
    state: SearchState,
) -> Result<SearchStateOutput<K>, BackendError> {
    let unwritable = unwritable_output(definition, &state.pattern);
    let result_sort = state.pattern.term.sort();
    let (diagnostics, readings) = diagnostics_output(state.diagnostics, &result_sort)?;
    // A reported state is an end: its conditions are spelled by the writing convention where its
    // path's steps recorded what they knew (`k_rust_backend::end_writer`).
    let written = k_rust_backend::end_writer::written_end(&state.pattern, &state.written);
    Ok(SearchStateOutput {
        state: match &written {
            Some(written) => encode_pattern_source(written)?,
            None => encode_constrained(&state.pattern)?,
        },
        diagnostics,
        readings,
        depth: state.depth,
        trace: state.trace.into_iter().map(trace_entry).collect(),
        branch: state.branch.into_iter().map(transition_id_output).collect(),
        observations: observations_output(Marking::Definition(definition), state.observations)?,
        unwritable,
    })
}

/// The output of a path witness, marked as [`search_state_output`] marks a state.
fn path_witness_output<K: WireKore>(
    definition: &BackendDefinition,
    witness: PathWitness,
) -> Result<PathWitnessOutput<K>, BackendError> {
    let unwritable = unwritable_output(definition, &witness.pattern);
    let result_sort = witness.pattern.term.sort();
    let (diagnostics, readings) = diagnostics_output(witness.diagnostics, &result_sort)?;
    Ok(PathWitnessOutput {
        id: witness.id.into_iter().map(transition_id_output).collect(),
        state: encode_constrained(&witness.pattern)?,
        diagnostics,
        readings,
        depth: witness.depth,
        trace: witness.trace.into_iter().map(trace_entry).collect(),
        observations: observations_output(Marking::Definition(definition), witness.observations)?,
        unwritable,
    })
}

/// The `open-point` failure of a stop open at `points`, in `rule`'s attempt where a rule's
/// attempt stopped there, at `term` where the stop carries it ([`OpenPointNames`]).
fn open_point_failure<K>(
    points: k_rust_backend::open_point::OpenPoints,
    rule: Option<String>,
    term: Option<K>,
    at: Option<OpenPointAtOutput>,
) -> SearchFailureOutput<K> {
    let (parameter, parameters) = OpenPointNames::of(points).fields();
    SearchFailureOutput::OpenPoint {
        parameter,
        parameters,
        points_kind: OpenPointsKindOutput::of(points),
        rule,
        term,
        at,
    }
}

/// Search publishes builtin failures only inside a simplification failure. A builtin failure is
/// a fact about the hook's arguments, or a hook provider's failure (`hook-failed`); a hook's stop
/// reaches search on the outer layer of the simplifier's result, never as a failure. A hook that
/// reached an open point is that point's failure (`open-point`), as from the simplifier.
fn builtin_search_failure_output<K: WireKore>(
    error: BuiltinError,
) -> Result<SearchFailureOutput<K>, BackendError> {
    let error = match error {
        BuiltinError::OpenPoint { points, term } => {
            return Ok(open_point_failure(
                points,
                None,
                Some(encode_term(&term)?),
                None,
            ));
        }
        BuiltinError::WrongArity { .. }
        | BuiltinError::UnexpectedSort { .. }
        | BuiltinError::AlternativeSortsDiffer { .. }
        | BuiltinError::IncompatibleMapSorts { .. }
        | BuiltinError::InvalidFloatToken { .. }
        | BuiltinError::HookFailed { .. } => builtin_failure_output(error),
    };
    Ok(SearchFailureOutput::Builtin { error })
}

fn builtin_failure_output(error: BuiltinError) -> BuiltinFailureOutput {
    match error {
        BuiltinError::WrongArity {
            hook,
            expected,
            actual,
        } => BuiltinFailureOutput::WrongArity {
            hook,
            expected,
            actual,
        },
        BuiltinError::UnexpectedSort {
            hook,
            expected,
            actual,
        } => BuiltinFailureOutput::UnexpectedSort {
            hook,
            expected: externalize::sort(&expected).to_string(),
            actual: externalize::sort(&actual).to_string(),
        },
        BuiltinError::AlternativeSortsDiffer {
            then_sort,
            else_sort,
        } => BuiltinFailureOutput::AlternativeSortsDiffer {
            then_sort: externalize::sort(&then_sort).to_string(),
            else_sort: externalize::sort(&else_sort).to_string(),
        },
        BuiltinError::IncompatibleMapSorts { left, right } => {
            BuiltinFailureOutput::IncompatibleMapSorts {
                left: externalize::sort(&left).to_string(),
                right: externalize::sort(&right).to_string(),
            }
        }
        BuiltinError::InvalidFloatToken { hook, token } => {
            BuiltinFailureOutput::InvalidFloatToken { hook, token }
        }
        BuiltinError::HookFailed {
            hook,
            provider,
            message,
        } => BuiltinFailureOutput::HookFailed {
            hook,
            provider,
            message,
        },
        BuiltinError::OpenPoint { .. } => unreachable!("an open point is no builtin failure"),
    }
}

fn translation_failure_output<K: WireKore>(
    error: TranslationError,
    result_sort: &Sort,
) -> Result<TranslationFailureOutput<K>, BackendError> {
    Ok(match error {
        TranslationError::MayDenoteSeveral(term) => TranslationFailureOutput::MayDenoteSeveral {
            term: encode_term(&term)?,
        },
        TranslationError::PlaceholderOutOfBounds {
            placeholder,
            arguments,
        } => TranslationFailureOutput::PlaceholderOutOfBounds {
            placeholder,
            arguments,
        },
        TranslationError::UnsupportedPredicate(predicate) => {
            TranslationFailureOutput::UnsupportedPredicate {
                predicate: predicate.into(),
            }
        }
        TranslationError::ParametricSort(sort) => TranslationFailureOutput::ParametricSort {
            sort: externalize::sort(&sort).to_string(),
        },
        TranslationError::SmtLemmaSurplusMappings { rule_id, terms } => {
            TranslationFailureOutput::SmtLemmaSurplusMappings {
                rule: rule_id,
                terms: terms.iter().map(encode_term).collect::<Result<_, _>>()?,
            }
        }
        TranslationError::SmtLemmaSurplusPredicates {
            rule_id,
            predicates,
        } => TranslationFailureOutput::SmtLemmaSurplusPredicates {
            rule: rule_id,
            predicates: predicates_output(predicates, result_sort)?,
        },
        TranslationError::MissingSmtLemmaVariable { rule_id, variable } => {
            TranslationFailureOutput::MissingSmtLemmaVariable {
                rule: rule_id,
                variable: encode_variable(&variable)?,
            }
        }
    })
}

fn condition_indeterminacy_output<K: WireKore>(
    reason: ConditionIndeterminacy,
    result_sort: &Sort,
) -> Result<ConditionIndeterminacyOutput<K>, BackendError> {
    Ok(match reason {
        ConditionIndeterminacy::NoSolver => ConditionIndeterminacyOutput::NoSolver,
        ConditionIndeterminacy::ImplicationIndeterminate => {
            ConditionIndeterminacyOutput::ImplicationIndeterminate
        }
        ConditionIndeterminacy::SmtUnknown(reason) => {
            ConditionIndeterminacyOutput::SmtUnknown { reason }
        }
        ConditionIndeterminacy::InconsistentPathCondition => {
            ConditionIndeterminacyOutput::InconsistentPathCondition
        }
        ConditionIndeterminacy::Untranslatable(error) => {
            ConditionIndeterminacyOutput::Untranslatable {
                error: translation_failure_output(error, result_sort)?,
            }
        }
        ConditionIndeterminacy::NonFunctionalBinding => {
            ConditionIndeterminacyOutput::NonFunctionalBinding
        }
        ConditionIndeterminacy::UnboundResultVariables(variables) => {
            ConditionIndeterminacyOutput::UnboundResultVariables { variables }
        }
    })
}

fn diagnostic_output<K: WireKore>(
    diagnostic: BackendDiagnostic,
    result_sort: &Sort,
) -> Result<BackendDiagnosticOutput<K>, BackendError> {
    Ok(match diagnostic {
        BackendDiagnostic::UndecidedCondition {
            rule_id,
            origin,
            reason,
            predicates,
            rule_variables,
        } => {
            let (predicates, rule_variables) =
                diagnostic::printable_condition(&predicates, &rule_variables);
            BackendDiagnosticOutput::UndecidedCondition {
                rule_id,
                origin: origin.as_ref().map(Into::into),
                reason: condition_indeterminacy_output(reason, result_sort)?,
                predicates: predicates
                    .iter()
                    .map(|predicate| encode_predicate(predicate, result_sort))
                    .collect::<Result<_, _>>()?,
                rule_variables: rule_variables
                    .into_iter()
                    .map(|rule_variable| RuleVariableOutput {
                        name: externalize::external_variable_name(&rule_variable.variable.name),
                        definition_name: rule_variable.definition_name,
                    })
                    .collect(),
            }
        }
        BackendDiagnostic::UndecidedPredicate { predicate, reason } => {
            BackendDiagnosticOutput::UndecidedPredicate {
                predicate: encode_predicate(&predicate, result_sort)?,
                reason: condition_indeterminacy_output(reason, result_sort)?,
            }
        }
        BackendDiagnostic::SimplificationBudgetExhausted { limit, subject } => {
            BackendDiagnosticOutput::SimplificationBudgetExhausted {
                limit,
                subject: match subject {
                    BudgetSubject::Term => BudgetSubjectOutput::Term,
                    BudgetSubject::Predicates => BudgetSubjectOutput::Predicates,
                },
            }
        }
        BackendDiagnostic::RuleConditionUnsimplified {
            rule_id,
            origin,
            limit,
        } => BackendDiagnosticOutput::RuleConditionUnsimplified {
            rule_id,
            origin: origin.as_ref().map(Into::into),
            limit,
        },
        BackendDiagnostic::RuleConditionFailed {
            rule_id,
            origin,
            failure,
        } => BackendDiagnosticOutput::RuleConditionFailed {
            rule_id,
            origin: origin.as_ref().map(Into::into),
            failure: simplification_failure_output(failure, result_sort)?,
        },
        BackendDiagnostic::UnsupportedHookUnevaluated { hook, reason } => {
            BackendDiagnosticOutput::UnsupportedHookUnevaluated {
                reason: k_rust_backend::registry_rows::refusal_text(&hook, &reason),
                resource_bound: reason.is_resource_bound(),
                hook,
            }
        }
        BackendDiagnostic::UndefinedInitialInstances { definedness } => {
            BackendDiagnosticOutput::UndefinedInitialInstances {
                definedness: definedness
                    .iter()
                    .map(|predicate| encode_predicate(predicate, result_sort))
                    .collect::<Result<_, _>>()?,
            }
        }
        BackendDiagnostic::WithdrawnStartStop { points } => {
            let (parameter, parameters) = OpenPointNames::of(points).fields();
            BackendDiagnosticOutput::WithdrawnStartStop {
                parameter,
                parameters,
                points_kind: OpenPointsKindOutput::of(points),
            }
        }
        BackendDiagnostic::ImplementationChosenValue { hook, class } => {
            BackendDiagnosticOutput::ImplementationChosenValue {
                row: super::chosen_row(&hook, class),
                hook,
                class: class.name().to_owned(),
            }
        }
        BackendDiagnostic::ContradictedClaim(claim) => {
            BackendDiagnosticOutput::ContradictedClaim(contradicted_claim_output(&claim)?)
        }
        BackendDiagnostic::ParameterReading(_) => {
            unreachable!("a reading is reported apart from the diagnostics (diagnostics_output)")
        }
    })
}

/// A reading of a parameter of KCore's registry that a step of a path took in default mode
/// (`k_rust_backend::open_point`, `BackendDiagnostic::ParameterReading`): `parameter` is the
/// parameter's registry name, `reading` one of its catalogue entry's readings, the one its
/// default or policy gave there. A state, leaf, candidate or match lists those of its path as
/// `readings`, sorted and each once, and omits the key when there are none; a strict-mode run
/// takes none. A state match (`stateMatches`) lists beside them those its own match took in
/// the run's reading mode.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct ReadingOutput {
    pub parameter: String,
    pub reading: String,
}

impl From<k_rust_backend::open_point::ParameterReading> for ReadingOutput {
    fn from(reading: k_rust_backend::open_point::ParameterReading) -> Self {
        Self {
            parameter: reading.parameter.to_owned(),
            reading: reading.reading.to_owned(),
        }
    }
}

/// A value krust picks for itself at a registry row whose choice gives `rest`
/// (`k_rust_backend::open_point::Parameter::krust_pick`, `unspecified` included): `row` the
/// row's registry name, `pick` the pick's name. Beside a list of `readings`, which names a pick
/// as it names any reading, a list of `picks` names those of them krust chose itself, so that a
/// consumer tells a pick from a decided reading of the same name at another row (`unspecified`
/// at float-to-int-non-finite, a pick, and a decided reading at a row whose choice gives it).
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PickOutput {
    pub row: String,
    pub pick: String,
}

/// The answer of a plain simplification (`Backend::simplify_json`): the simplified pattern
/// `state`, and the readings of open parameters its work took outside every reading scope
/// (`crate::backend::simplification::Simplified`), the conditions `state` rests on, with the
/// picks among them ([`picks_output`]); each list is omitted when empty, as a path's are.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[serde(bound(deserialize = "K: Deserialize<'de>"))]
pub struct SimplifyOutput<K = Value> {
    pub state: K,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub readings: Vec<ReadingOutput>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub picks: Vec<PickOutput>,
}

/// The distinct picks among `readings`, sorted ([`PickOutput`]), each read as a reading a
/// default-mode run took ([`k_rust_backend::open_point::is_recorded_krust_pick`]). Every surface
/// of this crate runs in default or strict mode alone ([`ReadingModeArg`], the command line),
/// and a strict run takes no pick, so a pick's name at its row is the pick a default run took;
/// none of an Explore scope reaches them.
pub fn picks_output(
    readings: impl IntoIterator<Item = k_rust_backend::open_point::ParameterReading>,
) -> Vec<PickOutput> {
    picks_named(
        readings
            .into_iter()
            .map(|reading| (reading.parameter, reading.reading)),
    )
}

/// The distinct picks among the wire's `readings` ([`picks_output`]).
pub fn picks_of_readings(readings: &[ReadingOutput]) -> Vec<PickOutput> {
    picks_named(
        readings
            .iter()
            .map(|reading| (reading.parameter.as_str(), reading.reading.as_str())),
    )
}

fn picks_named<'a>(readings: impl IntoIterator<Item = (&'a str, &'a str)>) -> Vec<PickOutput> {
    readings
        .into_iter()
        .filter(|(row, pick)| {
            k_rust_backend::open_point::is_recorded_krust_pick(
                k_rust_backend::open_point::ReadingMode::Default,
                row,
                pick,
            )
        })
        .map(|(row, pick)| PickOutput {
            row: row.to_owned(),
            pick: pick.to_owned(),
        })
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect()
}

/// The readings `readings` on the wire, in their order.
pub(crate) fn readings_output(
    readings: Vec<k_rust_backend::open_point::ParameterReading>,
) -> Vec<ReadingOutput> {
    readings.into_iter().map(ReadingOutput::from).collect()
}

/// A path's diagnostics on the wire: every diagnostic but the readings, in their order, and the
/// readings, sorted and each once ([`ReadingOutput`]).
fn diagnostics_output<K: WireKore>(
    diagnostics: Vec<BackendDiagnostic>,
    result_sort: &Sort,
) -> Result<(Vec<BackendDiagnosticOutput<K>>, Vec<ReadingOutput>), BackendError> {
    let readings = readings_output(k_rust_backend::diagnostic::parameter_readings(&diagnostics));
    let diagnostics = diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.parameter_reading().is_none())
        .map(|diagnostic| diagnostic_output(diagnostic, result_sort))
        .collect::<Result<_, _>>()?;
    Ok((diagnostics, readings))
}

fn candidate_output<K: WireKore>(
    marking: Marking<'_>,
    candidate: AppliedRule,
) -> Result<ExecutionCandidateOutput<K>, BackendError> {
    let unwritable = marking.of(&candidate.pattern);
    let result_sort = candidate.pattern.term.sort();
    let (diagnostics, readings) = diagnostics_output(candidate.diagnostics, &result_sort)?;
    Ok(ExecutionCandidateOutput {
        state: encode_constrained(&candidate.pattern)?,
        unique_id: candidate.unique_id,
        label: candidate.label,
        diagnostics,
        readings,
        unwritable,
    })
}

fn remainder_output<K: WireKore>(
    marking: Marking<'_>,
    remainder: RemainderBranch,
) -> Result<ExecutionRemainderOutput<K>, BackendError> {
    let unwritable = marking.of(&remainder.pattern);
    let result_sort = remainder.pattern.term.sort();
    let (diagnostics, readings) = diagnostics_output(remainder.diagnostics, &result_sort)?;
    Ok(ExecutionRemainderOutput {
        state: encode_constrained(&remainder.pattern)?,
        rule_ids: remainder.rule_ids,
        diagnostics,
        readings,
        unwritable,
    })
}

/// The wire candidates and remainder a halt reason reports, each absent when the reason reports
/// none.
type ExecutionCandidates<K> = (
    Option<Vec<ExecutionCandidateOutput<K>>>,
    Option<ExecutionRemainderOutput<K>>,
);

fn execution_candidates_output<K: WireKore>(
    marking: Marking<'_>,
    reason: HaltReason,
) -> Result<ExecutionCandidates<K>, BackendError> {
    match reason {
        HaltReason::Branch {
            branches,
            remainder,
            ..
        } => Ok((
            Some(
                branches
                    .into_iter()
                    .map(|candidate| candidate_output(marking, candidate))
                    .collect::<Result<_, _>>()?,
            ),
            remainder
                .map(|remainder| remainder_output(marking, *remainder))
                .transpose()?,
        )),
        HaltReason::CutPointRule { next_states, .. } => Ok((
            Some(
                next_states
                    .into_iter()
                    .map(|candidate| candidate_output(marking, candidate))
                    .collect::<Result<_, _>>()?,
            ),
            None,
        )),
        HaltReason::Stopped(_)
        | HaltReason::Stuck
        | HaltReason::Trivial { .. }
        | HaltReason::Vacuous { .. }
        | HaltReason::TerminalRule { .. }
        | HaltReason::StopUndecided { .. }
        | HaltReason::ProbeDifference { .. }
        | HaltReason::ProbeDone { .. }
        | HaltReason::ProbeMark { .. }
        | HaltReason::DepthBound { .. }
        | HaltReason::BreadthBound
        | HaltReason::WorkBound
        | HaltReason::Indeterminate(_)
        | HaltReason::Simplification(_) => Ok((None, None)),
    }
}

fn smt_failure_output<K: WireKore>(
    error: SmtError,
    result_sort: &Sort,
) -> Result<SmtFailureOutput<K>, BackendError> {
    Ok(match error {
        SmtError::Translation(error) => SmtFailureOutput::Translation {
            error: translation_failure_output(error, result_sort)?,
        },
        SmtError::Unavailable => SmtFailureOutput::Unavailable,
        SmtError::Unknown(reason) => SmtFailureOutput::Unknown { reason },
        SmtError::InconsistentGroundTruth => SmtFailureOutput::InconsistentGroundTruth,
        SmtError::SolverFault(reason) => SmtFailureOutput::SolverFault { reason },
        SmtError::MalformedScript {
            message,
            translation_blamed,
        } => SmtFailureOutput::MalformedScript {
            message,
            translation_blamed,
        },
        SmtError::MissingModel => SmtFailureOutput::MissingModel,
        SmtError::MissingModelValue(variable) => SmtFailureOutput::MissingModelValue {
            variable: encode_variable(&variable)?,
        },
        SmtError::InvalidModelValue { variable, value } => SmtFailureOutput::InvalidModelValue {
            variable: encode_variable(&variable)?,
            value,
        },
    })
}

fn satisfiability_output<K: WireKore>(
    satisfiability: Result<Satisfiability, SmtError>,
    result_sort: &Sort,
) -> Result<SatisfiabilityOutput<K>, BackendError> {
    Ok(match satisfiability {
        Ok(Satisfiability::Sat) => SatisfiabilityOutput::Sat,
        Ok(Satisfiability::Unsat) => SatisfiabilityOutput::Unsat,
        Ok(Satisfiability::Unknown(reason)) => SatisfiabilityOutput::Unknown { reason },
        Err(error) => SatisfiabilityOutput::Error {
            error: smt_failure_output(error, result_sort)?,
        },
    })
}

fn simplification_failure_output<K: WireKore>(
    error: SimplificationError,
    result_sort: &Sort,
) -> Result<SearchFailureOutput<K>, BackendError> {
    Ok(match error {
        SimplificationError::UnstatedDefinedness { reason } => {
            SearchFailureOutput::UnstatedDefinedness { reason }
        }
        SimplificationError::Builtin(error) => builtin_search_failure_output(error)?,
        SimplificationError::DisjunctiveResult {
            rule_id,
            alternatives,
        } => SearchFailureOutput::ConflictingResults {
            rules: vec![rule_id; alternatives],
        },
        SimplificationError::Smt { rule_id, error } => SearchFailureOutput::Smt {
            rule: Some(rule_id),
            error: smt_failure_output(error, result_sort)?,
        },
        SimplificationError::SmtPredicate { predicate, error } => {
            SearchFailureOutput::SmtPredicate {
                predicate: encode_predicate(&predicate, result_sort)?,
                error: smt_failure_output(error, result_sort)?,
            }
        }
        SimplificationError::IterationLimit { limit, term } => {
            SearchFailureOutput::IterationLimit {
                limit,
                term: Some(encode_term(&term)?),
            }
        }
        SimplificationError::EvaluationCycle { steps, term } => {
            SearchFailureOutput::EvaluationCycle {
                steps,
                term: encode_term(&term)?,
            }
        }
        SimplificationError::PredicateIterationLimit { limit, predicate } => {
            SearchFailureOutput::PredicateIterationLimit {
                limit,
                predicate: Some(encode_predicate(&predicate, result_sort)?),
            }
        }
        SimplificationError::InvalidBuiltinResultSymbol { hook, symbol } => {
            SearchFailureOutput::InvalidBuiltinResultSymbol {
                hook: hook.into(),
                symbol: symbol.into(),
            }
        }
        SimplificationError::UnsupportedHook { hook, reason, term } => {
            SearchFailureOutput::UnsupportedHook {
                reason: k_rust_backend::registry_rows::refusal_text(&hook, &reason),
                resource_bound: reason.is_resource_bound(),
                hook,
                term: encode_term(&term)?,
            }
        }
        SimplificationError::OpenPoint { points, term } => {
            open_point_failure(points, None, Some(encode_term(&term)?), None)
        }
        SimplificationError::UndecidedPremise { term } => SearchFailureOutput::UndecidedPremise {
            term: encode_term(&term)?,
        },
    })
}

fn indeterminate_failure_output<K: WireKore>(
    reason: IndeterminateReason,
    result_sort: &Sort,
) -> Result<SearchFailureOutput<K>, BackendError> {
    Ok(match reason {
        IndeterminateReason::SurvivingMacroOrAlias { symbol } => {
            SearchFailureOutput::SurvivingMacroOrAlias {
                symbol: symbol.to_string(),
            }
        }
        IndeterminateReason::Match {
            rule_id,
            substitution,
            remainder,
        } => SearchFailureOutput::Match {
            rule: rule_id,
            bindings: bindings_output(substitution)?,
            remainder: term_pairs_output(remainder)?,
        },
        IndeterminateReason::Instantiation {
            rule_id,
            missing_variables,
        } => SearchFailureOutput::Instantiation {
            rule: rule_id,
            missing_variables: missing_variables
                .iter()
                .map(encode_variable)
                .collect::<Result<_, _>>()?,
        },
        IndeterminateReason::Requires {
            rule_id,
            predicates,
        } => SearchFailureOutput::Requires {
            rule: rule_id,
            predicates: predicates_output(predicates, result_sort)?,
        },
        IndeterminateReason::Smt { rule_id, error } => SearchFailureOutput::Smt {
            rule: Some(rule_id),
            error: smt_failure_output(error, result_sort)?,
        },
        IndeterminateReason::Remainder {
            rule_ids,
            predicates,
            satisfiability,
        } => SearchFailureOutput::Remainder {
            rules: rule_ids,
            predicates: predicates_output(predicates, result_sort)?,
            satisfiability: satisfiability_output(satisfiability, result_sort)?,
        },
        IndeterminateReason::OpenPoint {
            rule_id,
            points,
            at,
        } => open_point_failure(points, Some(rule_id), None, OpenPointAtOutput::of(at)),
        // A constructor against an unvalued head: the entry that governs the head's value names
        // the answer (`direct_answer::failure_reason`).
        IndeterminateReason::UnstatedFact {
            rule_id,
            fact:
                k_rust_backend::matching::MissingFact::Apartness {
                    head,
                    ground,
                    constructor,
                },
        } => SearchFailureOutput::UnstatedApartness {
            rule: rule_id,
            head: head.to_string(),
            constructor: constructor.to_string(),
            entry: ground.entry().to_owned(),
        },
        // The match of the rule's left side was left undecided, as `Match` reports: the
        // silence it names is the leaf's detail (`describe`), and the output adds no field.
        IndeterminateReason::UnstatedFact { rule_id, .. } => SearchFailureOutput::Match {
            rule: rule_id,
            bindings: Vec::new(),
            remainder: Vec::new(),
        },
    })
}

fn incomplete_search_output<K: WireKore>(
    definition: &BackendDefinition,
    incomplete: IncompleteSearch,
) -> Result<IncompleteSearchOutput<K>, BackendError> {
    Ok(match incomplete {
        IncompleteSearch::DepthBound { state, open } => {
            let result_sort = state.pattern.term.sort();
            IncompleteSearchOutput::DepthBound {
                state: search_state_output(definition, state)?,
                open: open
                    .map(|reason| indeterminate_failure_output(reason, &result_sort))
                    .transpose()?,
            }
        }
        IncompleteSearch::BreadthBound { states, open } => {
            let open = open
                .into_iter()
                .map(|(index, reason)| {
                    let result_sort = states[index].pattern.term.sort();
                    Ok((index, indeterminate_failure_output(reason, &result_sort)?))
                })
                .collect::<Result<_, BackendError>>()?;
            IncompleteSearchOutput::BreadthBound {
                states: states
                    .into_iter()
                    .map(|state| search_state_output(definition, state))
                    .collect::<Result<_, _>>()?,
                open,
            }
        }
        IncompleteSearch::Indeterminate { state, reason } => {
            let result_sort = state.pattern.term.sort();
            IncompleteSearchOutput::Indeterminate {
                state: search_state_output(definition, state)?,
                reason: indeterminate_failure_output(reason, &result_sort)?,
            }
        }
        IncompleteSearch::Stopped { state, cause } => {
            stopped_search_output(definition, state, cause)?
        }
        // A stop at an open point met while simplifying a state is the open answer a stop in a
        // rule's attempt is, so the state is listed as `indeterminate`, its reason naming no
        // rule; the execution leaf of such a stop is `indeterminate` too (`halt_reason`).
        IncompleteSearch::Simplification {
            state,
            error: error @ SimplificationError::OpenPoint { .. },
        } => {
            let result_sort = state.pattern.term.sort();
            IncompleteSearchOutput::Indeterminate {
                state: search_state_output(definition, state)?,
                reason: simplification_failure_output(error, &result_sort)?,
            }
        }
        IncompleteSearch::Simplification { state, error } => {
            let result_sort = state.pattern.term.sort();
            IncompleteSearchOutput::Simplification {
                state: search_state_output(definition, state)?,
                error: simplification_failure_output(error, &result_sort)?,
            }
        }
        IncompleteSearch::Match {
            state,
            substitution,
            remainder,
        } => IncompleteSearchOutput::Match {
            state: search_state_output(definition, state)?,
            bindings: bindings_output(substitution)?,
            remainder: term_pairs_output(remainder)?,
        },
        IncompleteSearch::PlacementBound { state, bound } => {
            IncompleteSearchOutput::PlacementBound {
                state: search_state_output(definition, state)?,
                bound,
            }
        }
        IncompleteSearch::Smt { state, error } => {
            let result_sort = state.pattern.term.sort();
            IncompleteSearchOutput::Smt {
                state: search_state_output(definition, state)?,
                error: smt_failure_output(error, &result_sort)?,
            }
        }
    })
}

/// The entry of a state whose exploration stopped. A cancelled state is `cancelled`; an exhausted
/// stack keeps the `simplification` entry with the `stack-exhausted` failure kind it is published
/// as. Search arms no step deadline and counts no bound of polls, so a deadline or poll-bound
/// entry is an outcome its contract cannot produce, and a failed solver prelude leaves no answer
/// of the operation meaningful: all three are the operation's error. A hook module's exhausted
/// resource ends the state's exploration, and the wire has no entry for it, so the search stops
/// with it as the operation's error.
#[deny(clippy::wildcard_enum_match_arm)]
fn stopped_search_output<K: WireKore>(
    definition: &BackendDefinition,
    state: SearchState,
    cause: StopCause,
) -> Result<IncompleteSearchOutput<K>, BackendError> {
    match cause {
        StopCause::Cancelled => Ok(IncompleteSearchOutput::Cancelled {
            state: search_state_output(definition, state)?,
        }),
        StopCause::StackExhausted(_) => Ok(IncompleteSearchOutput::Simplification {
            state: search_state_output(definition, state)?,
            error: SearchFailureOutput::StackExhausted,
        }),
        StopCause::Deadline(_) => Err(BackendError::new(
            "search reported a step deadline, but search arms no step deadline",
        )),
        StopCause::PollBound(_) => Err(BackendError::new(
            "search reported a bound of polls, but search counts no polls",
        )),
        cause @ (StopCause::SolverPrelude(_) | StopCause::HookExhausted { .. }) => {
            Err(BackendError::from(cause))
        }
    }
}

/// The entries of the states a search left unexplored, then a `result-bound` entry when the
/// search stopped at its result bound: that entry concerns the whole search rather than a state,
/// so it follows every per-state entry.
fn incomplete_searches_output<K: WireKore, E>(
    definition: &BackendDefinition,
    incomplete: Vec<IncompleteSearch>,
    end: &SearchEnd<E>,
) -> Result<Vec<IncompleteSearchOutput<K>>, BackendError> {
    let mut output = incomplete
        .into_iter()
        .map(|incomplete| incomplete_search_output(definition, incomplete))
        .collect::<Result<Vec<_>, _>>()?;
    match end {
        SearchEnd::ResultBound(_) => output.push(IncompleteSearchOutput::ResultBound),
        // Nothing remained, or the frontier or the stopped state is among the entries.
        SearchEnd::Exhausted(_) | SearchEnd::BreadthBound(_) | SearchEnd::Stopped(_) => {}
    }
    Ok(output)
}

/// An execute request's answer to its backend result, by the request's `cancelledResult`:
/// under `error`, a run that a stop ended (`stopped`) answers that stop's error and converts no
/// leaf, and any other result is converted with a poll before each leaf, so a cancellation that
/// arrives during the conversion answers its error too; under `partial` the result is converted
/// whole, unpolled. With `counted` (the request set `stopCount`), each leaf reports its count of
/// arrivals at a stop. Each state the result reports is marked where it holds a value with no
/// writing in `definition`'s symbols ([`UnwritableOutput`]).
pub(super) fn execute_answer<K: WireKore, S: WireState<K>>(
    definition: &BackendDefinition,
    shape: CancelledResultOutput,
    counted: bool,
    asked: bool,
    result: k_rust_backend::rewrite::ExecutionResult,
) -> Result<ExecutionResult<K, S>, BackendError> {
    match (shape, &result.stopped) {
        (CancelledResultOutput::Error, Some(cause)) => Err(BackendError::from(cause.clone())),
        (CancelledResultOutput::Error, None) => {
            execution_response(definition, result, true, counted, asked)
        }
        (CancelledResultOutput::Partial, _) => {
            execution_response(definition, result, false, counted, asked)
        }
    }
}

/// The wire form of a backend execution result. With `polled` (`cancelledResult: error`), a stop
/// is polled before each leaf is converted, and a stop observed there answers `Err` with its cause
/// and converts no further leaf; without it nothing is polled, so a run that completed is
/// converted whole whenever a cancellation arrives. With `counted`, each leaf reports its count
/// of arrivals at a stop (`stops`); with `asked` (a stop condition), also every arrival it
/// passed (`arrivals`). A leaf's state is in the form `S` ([`WireState`]); everything else the
/// result holds as KORE is a `K`. A leaf's, a candidate's and a remainder's state, the marks'
/// included, an observation event's `before` and `after`, and a state match's state and bindings
/// carry the mark of a value with no writing in `definition`'s symbols ([`UnwritableOutput`]).
pub(super) fn execution_response<K: WireKore, S: WireState<K>>(
    definition: &BackendDefinition,
    result: k_rust_backend::rewrite::ExecutionResult,
    polled: bool,
    counted: bool,
    asked: bool,
) -> Result<ExecutionResult<K, S>, BackendError> {
    let marking = Marking::Definition(definition);
    let poll = || {
        if polled {
            k_rust_backend::stop::check().map_err(|stop| BackendError::from(stop.into_cause()))
        } else {
            Ok(())
        }
    };
    Ok(ExecutionResult {
        modality: result.modality.into(),
        leaves: result
            .leaves
            .into_iter()
            .map(|leaf| {
                poll()?;
                execution_leaf(marking, leaf, counted, asked)
            })
            .collect::<Result<_, BackendError>>()?,
        effects: effects_output(result.effects),
        discarded: result
            .discarded
            .into_iter()
            .map(uncommitted_observation_output)
            .collect(),
        coverage: result.coverage.map(run_coverage_output).transpose()?,
        work: result.work,
        polls: result.polls,
        expanded: result.expanded,
        stack_stops: result.stack_stops,
        smt_unknowns: result.smt_unknowns,
        implementation_chosen_values: result
            .implementation_chosen_values
            .iter()
            .map(Into::into)
            .collect(),
        contradicted_claims: result
            .contradicted_claims
            .iter()
            .map(contradicted_claim_output)
            .collect::<Result<_, _>>()?,
        allowance_refusals: result.allowance_refusals.iter().map(Into::into).collect(),
        unsupported_hooks: result.unsupported_hooks.iter().map(Into::into).collect(),
        short_circuit_readings: result
            .short_circuit_readings
            .iter()
            .map(short_circuit_reading_output)
            .collect::<Result<_, _>>()?,
        passed_stops: result
            .passed_stops
            .into_iter()
            .map(|passed| super::PassedStopOutput {
                rule: passed.rule,
                depth: passed.depth,
            })
            .collect(),
        state_matches: result
            .state_matches
            .map(|found| state_matches_output(marking, found))
            .transpose()?,
        extra_state_matches: result
            .extra_state_matches
            .into_iter()
            .map(|found| state_matches_output(marking, found))
            .collect::<Result<Vec<_>, BackendError>>()?,
        marks: result
            .marks
            .into_iter()
            .map(|mark| {
                poll()?;
                mark_output(mark, counted, asked)
            })
            .collect::<Result<_, BackendError>>()?,
    })
}

impl ExecutionMark<KorePattern> {
    /// A mark of an in-process probe in the form [`super::KoreExecutionResult::marks`] holds it:
    /// its leaf converted as a leaf of the result is, with `counted` and `asked` as the
    /// request's, and its facts.
    ///
    /// A probe's [`latched`](k_rust_backend::rewrite::Probe::latched) converts the mark it is
    /// told of with this, as the result converts it: a request that ends without a result (a
    /// refused stop condition, a cancellation answered with an error) gives no marks but those
    /// the probe kept. `counted` is whether the request set `stopCount` or has a stop condition,
    /// `asked` whether it has a stop condition.
    ///
    /// Its leaves, their candidates and remainders, and their observation events' states are
    /// marked as the result's are ([`ExecutionLeaf::unwritable`]): the mark carries the symbols
    /// of the run's definition that carry a hook ([`ProbeMark::hooked_symbols`]), which decide
    /// which values have a writing, so the conversion needs no definition and equals the
    /// result's own entry of [`ExecutionResult::marks`].
    ///
    /// # Errors
    ///
    /// As the conversion of the result's leaves: a halt or diagnostic with no wire form.
    pub fn of(mark: &ProbeMark, counted: bool, asked: bool) -> Result<Self, BackendError> {
        mark_output(mark.clone(), counted, asked)
    }
}

impl ExecutionMark<KorePattern, super::LeafState> {
    /// [`ExecutionMark::<KorePattern>::of`] with the leaf's state held as the backend has it, as
    /// in [`super::HeldExecutionResult::marks`], marked as it marks.
    ///
    /// # Errors
    ///
    /// As [`ExecutionMark::<KorePattern>::of`].
    pub fn held(mark: &ProbeMark, counted: bool, asked: bool) -> Result<Self, BackendError> {
        mark_output(mark.clone(), counted, asked)
    }
}

/// The wire form of a probe's mark, its leaves converted as [`execution_leaf`] converts them,
/// marked by the hooked symbols the mark carries ([`ProbeMark::hooked_symbols`]), which mark a
/// state as the run's definition does.
fn mark_output<K: WireKore, S: WireState<K>>(
    mark: ProbeMark,
    counted: bool,
    asked: bool,
) -> Result<ExecutionMark<K, S>, BackendError> {
    let facts = mark.facts;
    let marking = Marking::Hooked(&mark.hooked_symbols);
    Ok(ExecutionMark {
        index: mark.index,
        leaf: execution_leaf(marking, mark.leaf, counted, asked)?,
        leaves: mark
            .leaves
            .into_iter()
            .map(|leaf| execution_leaf(marking, leaf, counted, asked))
            .collect::<Result<_, _>>()?,
        facts: MarkFactsOutput {
            stack_stops: facts.stack_stops,
            smt_unknowns: facts.smt_unknowns,
            implementation_chosen_values: facts
                .implementation_chosen_values
                .iter()
                .map(Into::into)
                .collect(),
            contradicted_claims: facts
                .contradicted_claims
                .iter()
                .map(contradicted_claim_output)
                .collect::<Result<_, _>>()?,
            allowance_refusals: facts.allowance_refusals.iter().map(Into::into).collect(),
            unsupported_hooks: facts.unsupported_hooks.iter().map(Into::into).collect(),
            short_circuit_readings: facts
                .short_circuit_readings
                .iter()
                .map(short_circuit_reading_output)
                .collect::<Result<_, _>>()?,
            passed_stops: facts
                .passed_stops
                .into_iter()
                .map(|passed| super::PassedStopOutput {
                    rule: passed.rule,
                    depth: passed.depth,
                })
                .collect(),
        },
    })
}

/// The wire form of one leaf of a backend execution result ([`execution_response`]): its state,
/// candidates, its remainder and its observation events' states marked by `marking` where they
/// hold a value with no writing in the text's symbols ([`UnwritableOutput`]).
fn execution_leaf<K: WireKore, S: WireState<K>>(
    marking: Marking<'_>,
    leaf: k_rust_backend::rewrite::ExecutionLeaf,
    counted: bool,
    asked: bool,
) -> Result<ExecutionLeaf<K, S>, BackendError> {
    let unwritable = marking.of(&leaf.pattern);
    #[cfg(test)]
    tests::CONVERTED_LEAVES.with(|converted| converted.set(converted.get() + 1));
    let (reason, detail) = halt_reason(&leaf.halt_reason, &leaf.pattern.term.sort())?;
    let (rule_id, rule_label) = match &leaf.halt_reason {
        HaltReason::Trivial { rule_id, label, .. } => (rule_id.clone(), label.clone()),
        HaltReason::Stopped(_)
        | HaltReason::Stuck
        | HaltReason::Vacuous { .. }
        | HaltReason::Branch { .. }
        | HaltReason::CutPointRule { .. }
        | HaltReason::TerminalRule { .. }
        | HaltReason::StopUndecided { .. }
        | HaltReason::ProbeDifference { .. }
        | HaltReason::ProbeDone { .. }
        | HaltReason::ProbeMark { .. }
        | HaltReason::DepthBound { .. }
        | HaltReason::BreadthBound
        | HaltReason::WorkBound
        | HaltReason::Indeterminate(_)
        | HaltReason::Simplification(_) => (None, None),
    };
    let contradicted_total = match &leaf.halt_reason {
        HaltReason::Trivial {
            contradicted_total: Some(contradicted),
            ..
        }
        | HaltReason::Vacuous {
            contradicted_total: Some(contradicted),
            ..
        } => Some(contradicted_total_output(contradicted)?),
        HaltReason::Stopped(_)
        | HaltReason::Stuck
        | HaltReason::Trivial { .. }
        | HaltReason::Vacuous { .. }
        | HaltReason::Branch { .. }
        | HaltReason::CutPointRule { .. }
        | HaltReason::TerminalRule { .. }
        | HaltReason::StopUndecided { .. }
        | HaltReason::ProbeDifference { .. }
        | HaltReason::ProbeDone { .. }
        | HaltReason::ProbeMark { .. }
        | HaltReason::DepthBound { .. }
        | HaltReason::BreadthBound
        | HaltReason::WorkBound
        | HaltReason::Indeterminate(_)
        | HaltReason::Simplification(_) => None,
    };
    let result_sort = leaf.pattern.term.sort();
    let cause = match &leaf.halt_reason {
        // A depth-bound, terminal, cut-point, branch or probe-ended leaf whose state's claim a
        // strict run stopped at an open point stays the user's stop; its cause names the point.
        HaltReason::Indeterminate(reason)
        | HaltReason::DepthBound { open: Some(reason) }
        | HaltReason::TerminalRule {
            open: Some(reason), ..
        }
        | HaltReason::CutPointRule {
            open: Some(reason), ..
        }
        | HaltReason::Branch {
            open: Some(reason), ..
        }
        | HaltReason::ProbeDifference {
            open: Some(reason), ..
        }
        | HaltReason::ProbeDone {
            open: Some(reason), ..
        }
        // A mark's leaf is the probe-difference leaf of its point but for the halt, its cause
        // included (ruling T400-END (C), a8 2026-12-03).
        | HaltReason::ProbeMark {
            open: Some(reason), ..
        } => Some(indeterminate_failure_output(reason.clone(), &result_sort)?),
        HaltReason::Simplification(error) => {
            Some(simplification_failure_output(error.clone(), &result_sort)?)
        }
        HaltReason::Stopped(StopCause::StackExhausted(_)) => {
            Some(SearchFailureOutput::StackExhausted)
        }
        HaltReason::Stopped(_)
        | HaltReason::Stuck
        | HaltReason::Trivial { .. }
        | HaltReason::Vacuous { .. }
        | HaltReason::Branch { open: None, .. }
        | HaltReason::CutPointRule { open: None, .. }
        | HaltReason::TerminalRule { open: None, .. }
        | HaltReason::StopUndecided { .. }
        | HaltReason::ProbeDifference { open: None, .. }
        | HaltReason::ProbeDone { open: None, .. }
        | HaltReason::ProbeMark { open: None, .. }
        | HaltReason::DepthBound { open: None }
        | HaltReason::BreadthBound
        | HaltReason::WorkBound => None,
    };
    let (candidates, remainder) = execution_candidates_output(marking, leaf.halt_reason)?;
    let (diagnostics, readings) = diagnostics_output(leaf.diagnostics, &result_sort)?;
    Ok(ExecutionLeaf {
        state: S::of_leaf(leaf.pattern)?,
        diagnostics,
        picks: picks_of_readings(&readings),
        readings,
        candidates,
        remainder,
        depth: leaf.depth,
        reason,
        rule_id,
        rule_label,
        contradicted_total,
        cause,
        detail,
        trace: leaf.trace.into_iter().map(trace_entry).collect(),
        branch: leaf.branch.into_iter().map(transition_id_output).collect(),
        effects: effects_output(leaf.effects),
        observations: observations_output(marking, leaf.observations)?,
        stops: counted.then_some(leaf.stops),
        arrivals: asked.then_some(leaf.arrivals),
        unwritable,
    })
}

/// The wire form of a run's state matches ([`super::StateMatchesOutput`]), each state and each
/// chain step's bindings marked by `marking` ([`UnwritableOutput`]).
fn state_matches_output<K: WireKore>(
    marking: Marking<'_>,
    found: k_rust_backend::rewrite::StateMatches,
) -> Result<super::StateMatchesOutput<K>, BackendError> {
    Ok(super::StateMatchesOutput {
        first_clean_reach: found
            .first_clean_reach
            .map(|reach| state_match_output(marking, reach))
            .transpose()?,
        first_dirty_reach: found
            .first_dirty_reach
            .map(|reach| state_match_output(marking, reach))
            .transpose()?,
        dirty_reaches: found.dirty_reaches,
        undecided: found
            .undecided
            .into_iter()
            .map(|entry| {
                Ok(super::UndecidedStateMatchesOutput {
                    reason: undecided_match_reason_output(entry.reason),
                    count: entry.count,
                    first: state_match_output(marking, entry.first)?,
                })
            })
            .collect::<Result<_, BackendError>>()?,
        matched: found.matched,
        refuted: found.refuted,
        count_readings: super::CountReadingsOutput {
            refuted: readings_output(found.count_readings.refuted),
            dirty_reaches: readings_output(found.count_readings.dirty_reaches),
            matched: readings_output(found.count_readings.matched),
        },
        smt_unknowns: found.smt_unknowns,
        stack_stops: found.stack_stops,
        chain: found
            .chain
            .map(|chain| chain_matches_output(marking, chain))
            .transpose()?,
    })
}

fn undecided_match_reason_output(
    reason: k_rust_backend::rewrite::UndecidedMatchReason,
) -> super::UndecidedMatchReasonOutput {
    match reason {
        k_rust_backend::rewrite::UndecidedMatchReason::UndecidedState => {
            super::UndecidedMatchReasonOutput::UndecidedState
        }
        k_rust_backend::rewrite::UndecidedMatchReason::NotCeilFree => {
            super::UndecidedMatchReasonOutput::NotCeilFree
        }
        k_rust_backend::rewrite::UndecidedMatchReason::UndecidedMatch => {
            super::UndecidedMatchReasonOutput::UndecidedMatch
        }
        k_rust_backend::rewrite::UndecidedMatchReason::PlacementBound => {
            super::UndecidedMatchReasonOutput::PlacementBound
        }
    }
}

/// The wire form of a run's chain matching ([`super::ChainMatchesOutput`]); steps are numbered
/// from 1. Each state and each list of bindings is marked by `marking` ([`UnwritableOutput`]).
fn chain_matches_output<K: WireKore>(
    marking: Marking<'_>,
    found: k_rust_backend::rewrite::ChainMatches,
) -> Result<super::ChainMatchesOutput<K>, BackendError> {
    let key_bindings = |bindings: Vec<(k_rust_backend::term::Variable, Term)>| {
        bindings_output::<K>(bindings.into_iter().collect())
    };
    Ok(super::ChainMatchesOutput {
        first_clean_completion: found
            .first_clean_completion
            .map(|completion| chain_completion_output(marking, completion))
            .transpose()?,
        first_dirty_completion: found
            .first_dirty_completion
            .map(|completion| chain_completion_output(marking, completion))
            .transpose()?,
        dirty_completions: found.dirty_completions,
        undecided: found
            .undecided
            .into_iter()
            .map(|entry| {
                let (part, index) = match entry.part {
                    k_rust_backend::rewrite::ChainPart::Step(index) => {
                        (super::ChainPartOutput::Step, index)
                    }
                    k_rust_backend::rewrite::ChainPart::Unless(index) => {
                        (super::ChainPartOutput::Unless, index)
                    }
                };
                let bindings_unwritable =
                    marking.of_bound(entry.bindings.iter().map(|(_, value)| value));
                Ok(super::ChainUndecidedOutput {
                    part,
                    step: index + 1,
                    reason: undecided_match_reason_output(entry.reason),
                    count: entry.count,
                    first: state_match_output(marking, entry.first)?,
                    bindings: key_bindings(entry.bindings)?,
                    bindings_unwritable,
                })
            })
            .collect::<Result<_, BackendError>>()?,
        overflowed_paths: found.overflowed_paths,
        peak_partials: found.peak_partials,
        states: found.states,
        evaluations: found.evaluations,
        smt_unknowns: found.smt_unknowns,
        stack_stops: found.stack_stops,
    })
}

fn chain_completion_output<K: WireKore>(
    marking: Marking<'_>,
    found: k_rust_backend::rewrite::ChainCompletion,
) -> Result<super::ChainCompletionOutput<K>, BackendError> {
    let result_sort = found
        .steps
        .last()
        .expect("a completion has a step")
        .pattern
        .term
        .sort();
    let (diagnostics, mut readings) = diagnostics_output(found.diagnostics, &result_sort)?;
    // The completion holds under the readings its path's steps took and those counting its last
    // step's state took (`ChainCompletion::readings`), listed together, sorted, each once.
    readings.extend(readings_output(found.readings));
    readings.sort();
    readings.dedup();
    Ok(super::ChainCompletionOutput {
        steps: found
            .steps
            .into_iter()
            .enumerate()
            .map(|(index, hit)| {
                let unwritable = marking.of(&hit.pattern);
                let bindings_unwritable = marking.of_bound(hit.bindings.values());
                Ok(super::ChainStepMatchOutput {
                    step: index + 1,
                    depth: hit.depth,
                    state: encode_constrained(&hit.pattern)?,
                    bindings: bindings_output(hit.bindings)?,
                    unwritable,
                    bindings_unwritable,
                })
            })
            .collect::<Result<_, BackendError>>()?,
        diagnostics,
        readings,
        term_conjunction: found.term_conjunction,
    })
}

fn state_match_output<K: WireKore>(
    marking: Marking<'_>,
    found: k_rust_backend::rewrite::StateMatch,
) -> Result<super::StateMatchOutput<K>, BackendError> {
    let unwritable = marking.of(&found.pattern);
    let result_sort = found.pattern.term.sort();
    let (diagnostics, mut readings) = diagnostics_output(found.diagnostics, &result_sort)?;
    // The verdict holds under the readings its path's steps took and those its own match took
    // (`StateMatch::readings`), listed together, sorted, each once.
    readings.extend(readings_output(found.readings));
    readings.sort();
    readings.dedup();
    Ok(super::StateMatchOutput {
        depth: found.depth,
        state: encode_constrained(&found.pattern)?,
        diagnostics,
        readings,
        term_conjunction: found.term_conjunction,
        unwritable,
    })
}

fn run_coverage_output<K: WireKore>(
    coverage: k_rust_backend::coverage::RunCoverage,
) -> Result<RunCoverageOutput<K>, BackendError> {
    Ok(RunCoverageOutput {
        applied: coverage.applied.into_iter().collect(),
        matched: coverage.matched.into_iter().collect(),
        offered: coverage
            .offered
            .map(|offered| offered.into_iter().collect()),
        conditions: coverage
            .conditions
            .map(|rules| rules.into_iter().map(rule_conditions_output).collect())
            .transpose()?,
        applied_counts: coverage.applied_counts,
        committed: coverage
            .committed
            .map(|committed| committed.into_iter().collect()),
        guards: coverage
            .guards
            .map(|axioms| axioms.into_iter().map(axiom_guard_output).collect())
            .transpose()?,
        bindings: coverage.bindings.map(run_bindings_output),
        windows: coverage
            .windows
            .map(|windows| windows.into_iter().collect()),
        equation_edges: coverage
            .equation_edges
            .into_iter()
            .map(|(parent, child)| super::EquationEdgeOutput { parent, child })
            .collect(),
        tie_matched: coverage.tie_matched.into_iter().collect(),
        definedness_trusted: coverage.definedness_trusted.into_iter().collect(),
        prune_telemetry: coverage.prune_telemetry,
    })
}

fn run_bindings_output(bindings: k_rust_backend::coverage::RunBindings) -> super::BindingsOutput {
    super::BindingsOutput {
        operands: bindings
            .operands
            .into_iter()
            .map(|operands| super::AxiomOperandsOutput {
                axiom: operands.axiom,
                symbols: operands.symbols.into_iter().collect(),
            })
            .collect(),
        binders: bindings
            .binders
            .into_iter()
            .map(|values| super::BinderValuesOutput {
                axiom: values.binder.axiom,
                variable: values.binder.variable,
                values: values.values.iter().map(ToString::to_string).collect(),
                truncated: values.truncated,
                nonliteral: values.nonliteral,
            })
            .collect(),
        alternatives: bindings
            .alternatives
            .into_iter()
            .map(|alternative| super::FiredAlternativeOutput {
                axiom: alternative.axiom,
                lhs: alternative.lhs,
                rhs: alternative.rhs,
            })
            .collect(),
        paths: bindings.paths.map(|paths| {
            paths
                .into_iter()
                .map(|axiom| super::AxiomPathsOutput {
                    axiom: axiom.axiom,
                    paths: axiom
                        .paths
                        .into_iter()
                        .map(|path| super::SyntaxPathOutput {
                            symbols: path.symbols,
                            positions: path.positions,
                        })
                        .collect(),
                })
                .collect()
        }),
    }
}

/// The skeleton of the written `requires` of every rewrite rule and function equation of
/// `definition` that `axioms` names and whose `requires` is not empty, each as a run's
/// `coverage.guards` entry for it would give it with no node reached, no outcome and no
/// combination (k-rust-backend `coverage::skeletons`): what a reader needs to name the nodes of
/// a guard no run entered. In process only; no request carries it.
///
/// # Errors
/// An atom that cannot be encoded as KORE.
pub fn guard_skeletons(
    definition: &k_rust_backend::definition::BackendDefinition,
    axioms: &std::collections::BTreeSet<String>,
) -> Result<Vec<super::AxiomGuardOutput<KorePattern>>, BackendError> {
    k_rust_backend::coverage::skeletons(definition, axioms)
        .into_iter()
        .map(axiom_guard_output)
        .collect()
}

fn axiom_guard_output<K: WireKore>(
    guard: k_rust_backend::coverage::AxiomGuard,
) -> Result<super::AxiomGuardOutput<K>, BackendError> {
    use k_rust_backend::coverage::GuardShape;
    // A predicate atom is printed as a pattern of one fixed sort: a predicate denotes the same
    // in every sort.
    let predicate_sort = Sort::simple("SortBool");
    Ok(super::AxiomGuardOutput {
        axiom: guard.axiom,
        nodes: guard
            .nodes
            .into_iter()
            .map(|node| {
                Ok(super::GuardNodeOutput {
                    path: node.path,
                    shape: match node.shape {
                        GuardShape::Connective(connective) => super::GuardShapeOutput::Connective {
                            connective: connective.into(),
                        },
                        GuardShape::Equals(literal) => super::GuardShapeOutput::Equals { literal },
                        GuardShape::Term(term) => super::GuardShapeOutput::Term {
                            term: encode_term(&term)?,
                        },
                        GuardShape::Predicate(predicate) => super::GuardShapeOutput::Predicate {
                            term: encode_predicate(&predicate, &predicate_sort)?,
                        },
                    },
                    reached: node.reached.into_iter().map(Into::into).collect(),
                })
            })
            .collect::<Result<_, BackendError>>()?,
        outcomes: guard.outcomes.into_iter().map(Into::into).collect(),
        combinations: guard
            .combinations
            .into_iter()
            .map(|combination| super::CombinationOutput {
                atoms: combination.atoms.into_iter().map(Into::into).collect(),
                outcome: combination.outcome.into(),
            })
            .collect(),
        combinations_truncated: guard.combinations_truncated,
    })
}

fn rule_conditions_output<K: WireKore>(
    rule: k_rust_backend::coverage::RuleConditions,
) -> Result<RuleConditionsOutput<K>, BackendError> {
    Ok(RuleConditionsOutput {
        rule: rule.rule,
        records: rule
            .records
            .into_iter()
            .map(|record| {
                Ok(ConditionRecordOutput {
                    bindings: record
                        .bindings
                        .into_iter()
                        .map(|(variable, value)| {
                            Ok(RecordedBindingOutput {
                                variable: encode_variable(&variable)?,
                                value: recorded_value_output(value)?,
                            })
                        })
                        .collect::<Result<_, BackendError>>()?,
                    condition: record
                        .condition
                        .into_iter()
                        .map(condition_node_output)
                        .collect::<Result<_, _>>()?,
                    verdict: record.verdict.map(Into::into),
                    chosen: record.chosen,
                })
            })
            .collect::<Result<_, BackendError>>()?,
        truncated: rule.truncated,
    })
}

/// The node in its wire form; the recursion follows the condition as the rule writes it.
fn condition_node_output<K: WireKore>(
    node: k_rust_backend::coverage::ConditionNode,
) -> Result<ConditionNodeOutput<K>, BackendError> {
    use k_rust_backend::coverage::ConditionNode;
    let nodes = |nodes: Vec<ConditionNode>| {
        nodes
            .into_iter()
            .map(condition_node_output)
            .collect::<Result<Vec<_>, _>>()
    };
    Ok(match node {
        ConditionNode::Connective {
            connective,
            children,
            value,
        } => ConditionNodeOutput::Connective {
            connective: connective.into(),
            children: nodes(children)?,
            value: value.into(),
        },
        ConditionNode::Equals {
            literal,
            child,
            value,
        } => ConditionNodeOutput::Equals {
            literal,
            child: Box::new(condition_node_output(*child)?),
            value: value.into(),
        },
        ConditionNode::Atom(atom) => ConditionNodeOutput::Atom(ConditionAtomOutput {
            head: atom.head,
            hook: atom.hook,
            operands: atom
                .operands
                .into_iter()
                .map(recorded_value_output)
                .collect::<Result<_, _>>()?,
            reads: atom.reads,
            value: atom.value.into(),
        }),
    })
}

fn recorded_value_output<K: WireKore>(
    value: k_rust_backend::coverage::RecordedValue,
) -> Result<RecordedValueOutput<K>, BackendError> {
    use k_rust_backend::coverage::RecordedValue;
    Ok(match value {
        RecordedValue::Value(term) => RecordedValueOutput::Value {
            term: encode_term(&term)?,
        },
        RecordedValue::Unevaluated(term) => RecordedValueOutput::Unevaluated {
            term: encode_term(&term)?,
        },
        RecordedValue::Symbolic(term) => RecordedValueOutput::Symbolic {
            term: encode_term(&term)?,
        },
        RecordedValue::Undefined => RecordedValueOutput::Undefined,
        RecordedValue::Stopped => RecordedValueOutput::Stopped,
        RecordedValue::Omitted => RecordedValueOutput::Omitted,
    })
}

/// The response of a search of `definition`: each reported state is marked where it holds a value
/// with no writing ([`UnwritableOutput`]), as in [`path_search_response`],
/// [`pattern_search_response`] and [`path_pattern_search_response`].
pub(super) fn search_response<K: WireKore>(
    definition: &BackendDefinition,
    result: BackendSearchResult,
    schema_version: u32,
) -> Result<SearchResponse<K>, BackendError> {
    Ok(SearchResponse {
        schema_version,
        modality: ResultModalityOutput::StateSet,
        states: result
            .states
            .into_iter()
            .map(|state| search_state_output(definition, state))
            .collect::<Result<_, _>>()?,
        effects: effects_output(result.effects),
        incomplete: incomplete_searches_output(definition, result.incomplete, &result.end)?,
        initial_bottom: result.initial_bottom,
        implementation_chosen_values: result
            .implementation_chosen_values
            .iter()
            .map(Into::into)
            .collect(),
        contradicted_claims: result
            .contradicted_claims
            .iter()
            .map(contradicted_claim_output)
            .collect::<Result<_, _>>()?,
        allowance_refusals: result.allowance_refusals.iter().map(Into::into).collect(),
        unsupported_hooks: result.unsupported_hooks.iter().map(Into::into).collect(),
        short_circuit_readings: result
            .short_circuit_readings
            .iter()
            .map(short_circuit_reading_output)
            .collect::<Result<_, _>>()?,
        picks: picks_output(result.readings.iter().copied()),
        readings: readings_output(result.readings),
    })
}

pub(super) fn path_search_response<K: WireKore>(
    definition: &BackendDefinition,
    result: BackendPathSearchResult,
    schema_version: u32,
) -> Result<PathSearchResponse<K>, BackendError> {
    Ok(PathSearchResponse {
        schema_version,
        modality: ResultModalityOutput::PathSet,
        witnesses: result
            .witnesses
            .into_iter()
            .map(|witness| path_witness_output(definition, witness))
            .collect::<Result<_, _>>()?,
        effects: effects_output(result.effects),
        incomplete: incomplete_searches_output(definition, result.incomplete, &result.end)?,
        initial_bottom: result.initial_bottom,
        implementation_chosen_values: result
            .implementation_chosen_values
            .iter()
            .map(Into::into)
            .collect(),
        contradicted_claims: result
            .contradicted_claims
            .iter()
            .map(contradicted_claim_output)
            .collect::<Result<_, _>>()?,
        allowance_refusals: result.allowance_refusals.iter().map(Into::into).collect(),
        unsupported_hooks: result.unsupported_hooks.iter().map(Into::into).collect(),
        short_circuit_readings: result
            .short_circuit_readings
            .iter()
            .map(short_circuit_reading_output)
            .collect::<Result<_, _>>()?,
        picks: picks_output(result.readings.iter().copied()),
        readings: readings_output(result.readings),
    })
}

pub(super) fn pattern_search_response<K: WireKore>(
    definition: &BackendDefinition,
    result: BackendPatternSearchResult,
    schema_version: u32,
) -> Result<PatternSearchResponse<K>, BackendError> {
    Ok(PatternSearchResponse {
        schema_version,
        modality: ResultModalityOutput::StateSet,
        matches: result
            .matches
            .into_iter()
            .map(|found| {
                let result_sort = found.state.pattern.term.sort();
                let (diagnostics, readings) = diagnostics_output(found.diagnostics, &result_sort)?;
                Ok(SearchMatchOutput {
                    bindings: bindings_output(found.substitution)?,
                    constraints: predicates_output(found.constraints, &result_sort)?,
                    state: search_state_output(definition, found.state)?,
                    diagnostics,
                    readings,
                })
            })
            .collect::<Result<_, BackendError>>()?,
        effects: effects_output(result.effects),
        incomplete: incomplete_searches_output(definition, result.incomplete, &result.end)?,
        initial_bottom: result.initial_bottom,
        implementation_chosen_values: result
            .implementation_chosen_values
            .iter()
            .map(Into::into)
            .collect(),
        contradicted_claims: result
            .contradicted_claims
            .iter()
            .map(contradicted_claim_output)
            .collect::<Result<_, _>>()?,
        allowance_refusals: result.allowance_refusals.iter().map(Into::into).collect(),
        unsupported_hooks: result.unsupported_hooks.iter().map(Into::into).collect(),
        short_circuit_readings: result
            .short_circuit_readings
            .iter()
            .map(short_circuit_reading_output)
            .collect::<Result<_, _>>()?,
        picks: picks_output(result.readings.iter().copied()),
        readings: readings_output(result.readings),
    })
}

pub(super) fn path_pattern_search_response<K: WireKore>(
    definition: &BackendDefinition,
    result: BackendPatternPathSearchResult,
    schema_version: u32,
) -> Result<PathPatternSearchResponse<K>, BackendError> {
    Ok(PathPatternSearchResponse {
        schema_version,
        modality: ResultModalityOutput::PathSet,
        matches: result
            .matches
            .into_iter()
            .map(|found| {
                let result_sort = found.witness.pattern.term.sort();
                let (diagnostics, readings) = diagnostics_output(found.diagnostics, &result_sort)?;
                Ok(PathSearchMatchOutput {
                    bindings: bindings_output(found.substitution)?,
                    constraints: predicates_output(found.constraints, &result_sort)?,
                    witness: path_witness_output(definition, found.witness)?,
                    diagnostics,
                    readings,
                })
            })
            .collect::<Result<_, BackendError>>()?,
        effects: effects_output(result.effects),
        incomplete: incomplete_searches_output(definition, result.incomplete, &result.end)?,
        initial_bottom: result.initial_bottom,
        implementation_chosen_values: result
            .implementation_chosen_values
            .iter()
            .map(Into::into)
            .collect(),
        contradicted_claims: result
            .contradicted_claims
            .iter()
            .map(contradicted_claim_output)
            .collect::<Result<_, _>>()?,
        allowance_refusals: result.allowance_refusals.iter().map(Into::into).collect(),
        unsupported_hooks: result.unsupported_hooks.iter().map(Into::into).collect(),
        short_circuit_readings: result
            .short_circuit_readings
            .iter()
            .map(short_circuit_reading_output)
            .collect::<Result<_, _>>()?,
        picks: picks_output(result.readings.iter().copied()),
        readings: readings_output(result.readings),
    })
}

#[cfg(test)]
#[allow(clippy::wildcard_enum_match_arm)]
mod tests {
    use k_rust_backend::stop::Stoppable;

    use super::*;

    /// A search request's `readings` are read into named readings before the search: absent,
    /// none; an id naming no reading, a malformed request; a reading krust has no path for, a
    /// could-not-apply, each its own kind.
    #[test]
    fn a_search_requests_named_readings_are_refused_by_kind() {
        use crate::backend::{BackendErrorKind, named_readings};
        assert!(named_readings(&[]).unwrap().is_empty());
        let kind = |id: &str| named_readings(&[id.to_owned()]).unwrap_err().kind();
        assert_eq!(
            kind("kk:t03-applied-rule-blocks#no-such-reading"),
            Some(BackendErrorKind::InvalidReadings)
        );
        assert_eq!(
            kind("kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"),
            Some(BackendErrorKind::ReadingNotApplied)
        );
        let named = named_readings(&["kk:t538-bytes-mint-signedness#signed".to_owned()]).unwrap();
        assert_eq!(named.readings().len(), 1);
    }

    thread_local! {
        /// Leaves `execution_response` converted on this thread.
        pub(super) static CONVERTED_LEAVES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    /// A backend result of three finished `Stuck` leaves, `a`, `b` and `c`, beside its
    /// definition.
    fn three_finished_leaves() -> (
        k_rust_backend::definition::BackendDefinition,
        k_rust_backend::rewrite::ExecutionResult,
    ) {
        use k_rust_backend::{
            definition::BackendDefinition,
            rewrite::{ExecutionOptions, execute_disjunction_with_solver_and_observer},
            search::ResultModality,
            smt::NoSolver,
        };
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}()]
                symbol b{}() : SortS{} [constructor{}()]
                symbol c{}() : SortS{} [constructor{}()]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let initial = ["a{}()", "b{}()", "c{}()"]
            .map(|source| {
                definition
                    .admit_unverified(&parse_pattern(source).unwrap(), &[])
                    .internalize_pattern()
                    .unwrap()
            })
            .to_vec();
        let result = execute_disjunction_with_solver_and_observer(
            &definition,
            initial,
            ExecutionOptions {
                result_modality: ResultModality::PathSet,
                ..ExecutionOptions::default()
            },
            &NoSolver,
            |_| {},
        );
        (definition, result)
    }

    /// Under `cancelledResult: error` the conversion of a result polls before each leaf, so a
    /// cancellation observed there answers its error having converted no leaf; under `partial`
    /// a completed run's leaves are all converted whenever a cancellation arrives.
    #[test]
    fn a_cancellation_during_the_conversion_is_observed_under_error() {
        let (definition, result) = three_finished_leaves();
        assert_eq!(result.leaves.len(), 3);
        let token = k_rust_backend::stop::CancellationToken::new();
        token.cancel();

        CONVERTED_LEAVES.with(|converted| converted.set(0));
        let error = token
            .scope(|| {
                execution_response::<KorePattern, KorePattern>(
                    &definition,
                    result.clone(),
                    true,
                    false,
                    false,
                )
            })
            .unwrap_err();
        assert_eq!(error.stop_cause(), Some(&StopCause::Cancelled), "{error}");
        assert_eq!(CONVERTED_LEAVES.with(std::cell::Cell::get), 0);

        CONVERTED_LEAVES.with(|converted| converted.set(0));
        let converted = token
            .scope(|| {
                execution_response::<KorePattern, KorePattern>(
                    &definition,
                    result,
                    false,
                    false,
                    false,
                )
            })
            .unwrap();
        assert_eq!(converted.leaves.len(), 3);
        assert_eq!(CONVERTED_LEAVES.with(std::cell::Cell::get), 3);
    }

    /// The answer a request selects for a completed run inside a cancelled scope: under `error`
    /// the conversion's poll observes the cancellation and answers it having converted no leaf,
    /// and a run that a stop ended answers that stop without converting; under `partial` the
    /// leaves are converted whole.
    #[test]
    fn an_error_shaped_request_answers_a_cancellation_its_conversion_observes() {
        let (definition, result) = three_finished_leaves();
        assert_eq!(result.stopped, None);
        let token = k_rust_backend::stop::CancellationToken::new();
        token.cancel();

        CONVERTED_LEAVES.with(|converted| converted.set(0));
        let error = token
            .scope(|| {
                execute_answer::<KorePattern, KorePattern>(
                    &definition,
                    CancelledResultOutput::Error,
                    false,
                    false,
                    result.clone(),
                )
            })
            .unwrap_err();
        assert_eq!(error.stop_cause(), Some(&StopCause::Cancelled), "{error}");
        assert_eq!(CONVERTED_LEAVES.with(std::cell::Cell::get), 0);

        let stopped = k_rust_backend::rewrite::ExecutionResult {
            stopped: Some(StopCause::Cancelled),
            ..result.clone()
        };
        let error = execute_answer::<KorePattern, KorePattern>(
            &definition,
            CancelledResultOutput::Error,
            false,
            false,
            stopped,
        )
        .unwrap_err();
        assert_eq!(error.stop_cause(), Some(&StopCause::Cancelled), "{error}");
        assert_eq!(CONVERTED_LEAVES.with(std::cell::Cell::get), 0);

        let converted = token
            .scope(|| {
                execute_answer::<KorePattern, KorePattern>(
                    &definition,
                    CancelledResultOutput::Partial,
                    false,
                    false,
                    result,
                )
            })
            .unwrap();
        assert_eq!(converted.leaves.len(), 3);
        assert_eq!(CONVERTED_LEAVES.with(std::cell::Cell::get), 3);
    }

    /// `cancelledResult` reads `partial` and `error`, defaults to `partial`, and writes back the
    /// same text.
    #[test]
    fn cancelled_result_round_trips_on_the_wire() {
        for (text, value) in [
            ("\"partial\"", CancelledResultOutput::Partial),
            ("\"error\"", CancelledResultOutput::Error),
        ] {
            assert_eq!(
                serde_json::from_str::<CancelledResultOutput>(text).unwrap(),
                value
            );
            assert_eq!(serde_json::to_string(&value).unwrap(), text);
        }
        assert_eq!(
            CancelledResultOutput::default(),
            CancelledResultOutput::Partial
        );
        let request = |extra: &str| {
            serde_json::from_str::<super::super::ExecuteRequest>(&format!(
                r#"{{"state": {{"format": "KORE", "version": 1, "term": {{"tag": "Top", "sort": {{"tag": "SortApp", "name": "SortS", "args": []}}}}}}{extra}}}"#
            ))
            .unwrap()
            .cancelled_result
        };
        assert_eq!(request(""), CancelledResultOutput::Partial);
        assert_eq!(
            request(r#", "cancelledResult": "error""#),
            CancelledResultOutput::Error
        );
        assert_eq!(
            request(r#", "cancelledResult": "partial""#),
            CancelledResultOutput::Partial
        );
    }

    #[test]
    fn raw_kore_fields_accept_deep_patterns() {
        use k_rust_kore::kore::ast::{Pattern, Sort as KoreSort};

        let sort = KoreSort::Application {
            name: "SortK".into(),
            arguments: Vec::new(),
        };
        let pattern = (0..512).fold(Pattern::Top { sort: sort.clone() }, |argument, _| {
            Pattern::Not {
                sort: sort.clone(),
                argument: Box::new(argument),
            }
        });
        let raw = <Box<RawValue> as WireKore>::from_source(&pattern).unwrap();
        assert_eq!(raw.get(), kore_json::source_to_string(&pattern));
    }

    #[test]
    fn every_search_failure_has_a_solver_availability_projection() {
        let cases = [
            (SearchFailureOutput::StackExhausted, false),
            (
                SearchFailureOutput::UnstatedDefinedness {
                    reason: "term conjunction".into(),
                },
                false,
            ),
            (
                SearchFailureOutput::SurvivingMacroOrAlias { symbol: "m".into() },
                false,
            ),
            (
                SearchFailureOutput::Builtin {
                    error: BuiltinFailureOutput::AlternativeSortsDiffer {
                        then_sort: "A".into(),
                        else_sort: "B".into(),
                    },
                },
                false,
            ),
            (
                SearchFailureOutput::ConflictingResults { rules: vec![] },
                false,
            ),
            (
                SearchFailureOutput::Smt {
                    rule: Some("r".into()),
                    error: SmtFailureOutput::Unavailable,
                },
                true,
            ),
            (
                SearchFailureOutput::Smt {
                    rule: None,
                    error: SmtFailureOutput::Unknown {
                        reason: "unknown".into(),
                    },
                },
                false,
            ),
            (
                SearchFailureOutput::SmtPredicate {
                    predicate: Value::Null,
                    error: SmtFailureOutput::Unavailable,
                },
                true,
            ),
            (
                SearchFailureOutput::SmtPredicate {
                    predicate: Value::Null,
                    error: SmtFailureOutput::Unknown {
                        reason: "unknown".into(),
                    },
                },
                false,
            ),
            (
                SearchFailureOutput::InconsistentGroundTruth { rule: None },
                false,
            ),
            (
                SearchFailureOutput::IterationLimit {
                    limit: 1,
                    term: None,
                },
                false,
            ),
            (
                SearchFailureOutput::PredicateIterationLimit {
                    limit: 1,
                    predicate: None,
                },
                false,
            ),
            (
                SearchFailureOutput::EvaluationCycle {
                    steps: 2,
                    term: Value::Null,
                },
                false,
            ),
            (
                SearchFailureOutput::InvalidBuiltinResultSymbol {
                    hook: "h".into(),
                    symbol: "s".into(),
                },
                false,
            ),
            (
                SearchFailureOutput::UnsupportedHook {
                    hook: "h".into(),
                    reason: "unsupported".into(),
                    resource_bound: false,
                    term: Value::Null,
                },
                false,
            ),
            (
                SearchFailureOutput::Match {
                    rule: "r".into(),
                    bindings: vec![],
                    remainder: vec![],
                },
                false,
            ),
            (
                SearchFailureOutput::Instantiation {
                    rule: "r".into(),
                    missing_variables: vec![],
                },
                false,
            ),
            (
                SearchFailureOutput::Requires {
                    rule: "r".into(),
                    predicates: vec![],
                },
                true,
            ),
            (
                SearchFailureOutput::Concreteness {
                    rule: "r".into(),
                    variable: Value::Null,
                },
                false,
            ),
            (
                SearchFailureOutput::Remainder {
                    rules: vec![],
                    predicates: vec![],
                    satisfiability: SatisfiabilityOutput::Error {
                        error: SmtFailureOutput::Unavailable,
                    },
                },
                true,
            ),
            (
                SearchFailureOutput::Remainder {
                    rules: vec![],
                    predicates: vec![],
                    satisfiability: SatisfiabilityOutput::Unknown {
                        reason: "unknown".into(),
                    },
                },
                false,
            ),
            (
                SearchFailureOutput::Remainder {
                    rules: vec![],
                    predicates: vec![],
                    satisfiability: SatisfiabilityOutput::Error {
                        error: SmtFailureOutput::Unknown {
                            reason: "unknown".into(),
                        },
                    },
                },
                false,
            ),
        ];
        for (failure, expected) in cases {
            assert_eq!(failure.solver_unavailable(), expected, "{failure:?}");
        }
    }

    fn assert_typescript_variant_fields(union: &str, kind: &str, fields: &[&str]) {
        for source in [
            include_str!("../../../k-rust-napi/typescript/index.ts"),
            include_str!("../../../k-rust-wasm/typescript/index.ts"),
        ] {
            let declaration = source
                .split_once(&format!("export type {union} ="))
                .unwrap()
                .1
                .split("\nexport type ")
                .next()
                .unwrap();
            let variant = declaration
                .split("  | {")
                .find(|part| part.contains(&format!("kind: '{kind}'")))
                .unwrap_or_else(|| panic!("{union} has no {kind} variant"));
            let compact: String = variant.split_whitespace().collect();
            for field in fields {
                assert!(
                    compact.contains(&format!("{field}:")),
                    "{union}.{kind} is missing {field} in a TypeScript declaration"
                );
            }
        }
    }

    #[test]
    fn builtin_failure_field_names_match_both_typescript_declarations() {
        let cases = [(
            BuiltinFailureOutput::AlternativeSortsDiffer {
                then_sort: "A".into(),
                else_sort: "B".into(),
            },
            serde_json::json!({"kind": "alternative-sorts-differ", "thenSort": "A", "elseSort": "B"}),
        )];
        for (failure, expected) in cases {
            let value = serde_json::to_value(&failure).unwrap();
            assert_eq!(value, expected);
            let kind = value["kind"].as_str().unwrap();
            let fields: Vec<_> = value
                .as_object()
                .unwrap()
                .keys()
                .map(String::as_str)
                .collect();
            assert_typescript_variant_fields("BuiltinFailure", kind, &fields);
            assert_eq!(
                serde_json::from_value::<BuiltinFailureOutput>(value).unwrap(),
                failure
            );
        }
    }

    #[test]
    fn branch_remainder_keeps_its_own_typed_diagnostics() {
        let remainder = RemainderBranch {
            pattern: k_rust_backend::rewrite::Pattern {
                term: Term::variable(k_rust_backend::term::Variable::new(
                    "X",
                    Sort::simple("SortS"),
                )),
                constraints: Vec::new(),
            },
            rule_ids: vec!["r".into()],
            effects: Vec::new(),
            simplifications: Vec::new(),
            written: Vec::new(),
            indeterminate: None,
            diagnostics: vec![BackendDiagnostic::SimplificationBudgetExhausted {
                limit: 3,
                subject: BudgetSubject::Predicates,
            }],
            observations: Vec::new(),
        };
        let (candidates, remainder) = execution_candidates_output::<KorePattern>(
            Marking::Hooked(&HookedSymbols::default()),
            HaltReason::Branch {
                branches: Vec::new(),
                remainder: Some(Box::new(remainder)),
                open: None,
            },
        )
        .unwrap();
        assert!(candidates.unwrap().is_empty());
        let value = serde_json::to_value(remainder.unwrap()).unwrap();
        assert_eq!(value["ruleIds"], serde_json::json!(["r"]));
        assert_eq!(value["state"]["format"], "KORE");
        assert_eq!(
            value["diagnostics"],
            serde_json::json!([{
                "kind": "simplification-budget-exhausted",
                "limit": 3,
                "subject": "predicates"
            }])
        );
    }

    #[test]
    fn diagnostic_wire_variants_round_trip_and_reject_unknown_fields() {
        let predicate = serde_json::json!({"format":"KORE","version":1,"term":{"tag":"Top","sort":{"tag":"SortApp","name":"SortS","args":[]}}});
        let reasons = [
            serde_json::json!({"kind":"no-solver"}),
            serde_json::json!({"kind":"implication-indeterminate"}),
            serde_json::json!({"kind":"smt-unknown","reason":"timeout"}),
            serde_json::json!({"kind":"inconsistent-path-condition"}),
            serde_json::json!({"kind":"untranslatable","error":{"kind":"unsupported-predicate","predicate":"p"}}),
            serde_json::json!({"kind":"non-functional-binding"}),
            serde_json::json!({"kind":"unbound-result-variables","variables":["Y"]}),
        ];
        let mut variants = vec![
            serde_json::json!({"kind":"simplification-budget-exhausted","limit":3,"subject":"term"}),
            serde_json::json!({"kind":"simplification-budget-exhausted","limit":3,"subject":"predicates"}),
            serde_json::json!({"kind":"rule-condition-unsimplified","ruleId":"r","limit":3}),
            serde_json::json!({"kind":"rule-condition-unsimplified","ruleId":"UNKNOWN","origin":{"source":"Source(test.k)","location":"Location(3,3,3,20)"},"limit":3}),
            serde_json::json!({"kind":"rule-condition-failed","ruleId":"r","failure":{"kind":"conflicting-results","rules":["e","e"]}}),
            serde_json::json!({"kind":"rule-condition-failed","ruleId":"UNKNOWN","origin":{"source":"Source(test.k)","location":"Location(3,3,3,20)"},"failure":{"kind":"conflicting-results","rules":["e","e"]}}),
            serde_json::json!({"kind":"unsupported-hook-unevaluated","hook":"H.f","reason":"no evaluator"}),
        ];
        for reason in reasons {
            variants.push(serde_json::json!({"kind":"undecided-condition","ruleId":"r","reason":reason,"predicates":[predicate],"ruleVariables":[]}));
            variants.push(serde_json::json!({"kind":"undecided-predicate","reason":reason,"predicate":predicate}));
        }
        variants.push(serde_json::json!({"kind":"undecided-condition","ruleId":"r","reason":{"kind":"no-solver"},"predicates":[predicate],"ruleVariables":[{"name":"Eq-hY","definitionName":"Y"}]}));
        variants.push(serde_json::json!({"kind":"undecided-condition","ruleId":"UNKNOWN","origin":{"source":"Source(test.k)","location":"Location(3,3,3,20)"},"reason":{"kind":"no-solver"},"predicates":[predicate],"ruleVariables":[]}));
        for expected in variants {
            let decoded: BackendDiagnosticOutput =
                serde_json::from_value(expected.clone()).unwrap();
            assert_eq!(serde_json::to_value(decoded).unwrap(), expected);
        }
        assert!(
            serde_json::from_value::<BackendDiagnosticOutput>(serde_json::json!({
                "kind":"undecided-condition","ruleId":"r","reason":{"kind":"no-solver"},"predicates":[],
                "ruleVariables":[{"name":"Eq-hY","definitionName":"Y","extra":true}]
            }))
            .is_err()
        );
        assert!(
            serde_json::from_value::<BackendDiagnosticOutput>(serde_json::json!({
                "kind":"simplification-budget-exhausted","limit":3,"subject":"term","extra":true
            }))
            .is_err()
        );
    }

    /// A rule condition whose simplification failed is reported with the rule and the failure in
    /// the simplification-failure encoding, and decodes to the same output.
    #[test]
    fn rule_condition_failed_round_trips_through_the_wire() {
        use k_rust_backend::{rule::Predicate, smt::SmtError};

        let sort = Sort::simple("SortS");
        let cases = [
            (
                SimplificationError::DisjunctiveResult {
                    rule_id: "or-equation".into(),
                    alternatives: 2,
                },
                serde_json::json!({"kind":"conflicting-results","rules":["or-equation","or-equation"]}),
            ),
            (
                SimplificationError::SmtPredicate {
                    predicate: Box::new(Predicate::True),
                    error: SmtError::Unavailable,
                },
                serde_json::json!({
                    "kind":"smt-predicate",
                    "predicate":encode_predicate::<KorePattern>(&Predicate::True, &sort).unwrap(),
                    "error":{"kind":"unavailable"}
                }),
            ),
        ];
        for (failure, encoded) in cases {
            let output = diagnostic_output::<KorePattern>(
                BackendDiagnostic::RuleConditionFailed {
                    rule_id: "guarded".into(),
                    origin: None,
                    failure,
                },
                &sort,
            )
            .unwrap();
            let value = serde_json::to_value(&output).unwrap();
            assert_eq!(
                value,
                serde_json::json!({"kind":"rule-condition-failed","ruleId":"guarded","failure":encoded})
            );
            let decoded: BackendDiagnosticOutput = serde_json::from_value(value.clone()).unwrap();
            assert_eq!(serde_json::to_value(decoded).unwrap(), value);
        }
        assert_typescript_variant_fields(
            "BackendDiagnostic",
            "rule-condition-failed",
            &["ruleId", "origin?", "failure"],
        );
    }

    #[test]
    fn diagnostic_predicates_use_kore_json_patterns() {
        use k_rust_backend::rule::Predicate;

        let sort = Sort::simple("SortS");
        let expected =
            serde_json::to_value(encode_predicate::<KorePattern>(&Predicate::True, &sort).unwrap())
                .unwrap();
        let condition = diagnostic_output::<KorePattern>(
            BackendDiagnostic::UndecidedCondition {
                rule_id: "r".into(),
                origin: None,
                reason: ConditionIndeterminacy::NoSolver,
                predicates: vec![Predicate::True],
                rule_variables: Vec::new(),
            },
            &sort,
        )
        .unwrap();
        let predicate = diagnostic_output::<KorePattern>(
            BackendDiagnostic::UndecidedPredicate {
                predicate: Predicate::True,
                reason: ConditionIndeterminacy::NoSolver,
            },
            &sort,
        )
        .unwrap();
        assert_eq!(
            serde_json::to_value(condition).unwrap()["predicates"][0],
            expected
        );
        assert_eq!(
            serde_json::to_value(predicate).unwrap()["predicate"],
            expected
        );
        assert_eq!(expected["format"], "KORE");
        assert_eq!(expected["term"]["tag"], "Top");
    }

    /// An undecided condition lists the equation variables its predicates name, by their
    /// printed spelling and their definition name; a request variable spelled like one keeps its
    /// name and the equation variable is printed renamed apart. A variable of the subject that
    /// carries an equation's marker, as another equation's variable does, is not listed.
    #[test]
    fn undecided_condition_names_its_equation_variables_on_the_wire() {
        use k_rust_backend::{rule::Predicate, term::Variable};

        let sort = Sort::simple("SortS");
        let variable = |name: &str| Term::variable(Variable::new(name, sort));
        let output = diagnostic_output::<KorePattern>(
            BackendDiagnostic::UndecidedCondition {
                rule_id: "r".into(),
                origin: None,
                reason: ConditionIndeterminacy::UnboundResultVariables(vec!["VarY".into()]),
                predicates: vec![
                    Predicate::Equals(variable("Eq#VarY"), variable("Eq-hVarY")),
                    Predicate::Equals(variable("Eq#VarZ"), variable("Eq#VarW")),
                ],
                rule_variables: vec![
                    Variable::new("Eq#VarY", sort),
                    Variable::new("Eq#VarZ", sort),
                ],
            },
            &sort,
        )
        .unwrap();
        let value = serde_json::to_value(&output).unwrap();
        assert_eq!(
            value["ruleVariables"],
            serde_json::json!([
                {"name": "Eq-hVarY-bapart0", "definitionName": "VarY"},
                {"name": "Eq-hVarZ", "definitionName": "VarZ"},
            ])
        );
        assert_eq!(
            value["reason"],
            serde_json::json!({"kind": "unbound-result-variables", "variables": ["VarY"]})
        );
        let names = |predicate: &Value| {
            [
                &predicate["term"]["first"]["name"],
                &predicate["term"]["second"]["name"],
            ]
            .map(|name| name.as_str().unwrap().to_owned())
        };
        assert_eq!(
            names(&value["predicates"][0]),
            ["Eq-hVarY-bapart0", "Eq-hVarY"]
        );
        assert_eq!(names(&value["predicates"][1]), ["Eq-hVarZ", "Eq-hVarW"]);
        let decoded: BackendDiagnosticOutput = serde_json::from_value(value.clone()).unwrap();
        assert_eq!(serde_json::to_value(decoded).unwrap(), value);

        let mut without = value;
        without.as_object_mut().unwrap().remove("ruleVariables");
        let BackendDiagnosticOutput::UndecidedCondition { rule_variables, .. } =
            serde_json::from_value::<BackendDiagnosticOutput>(without).unwrap()
        else {
            panic!("an undecided condition");
        };
        assert!(rule_variables.is_empty(), "the list defaults to empty");
        assert_typescript_variant_fields(
            "BackendDiagnostic",
            "undecided-condition",
            &["ruleId", "reason", "predicates", "ruleVariables"],
        );
    }

    /// An undecided condition names its equation's first written sentence as the rule catalog
    /// lists it, so equations that share the id `UNKNOWN` are told apart; the field is omitted
    /// when the backend has no sentence for the equation.
    #[test]
    fn undecided_condition_names_its_equations_first_sentence_on_the_wire() {
        use k_rust_backend::rule::{Predicate, RuleOrigin};

        let sort = Sort::simple("SortS");
        let condition = |origin| {
            diagnostic_output::<KorePattern>(
                BackendDiagnostic::UndecidedCondition {
                    rule_id: "UNKNOWN".into(),
                    origin,
                    reason: ConditionIndeterminacy::NoSolver,
                    predicates: vec![Predicate::True],
                    rule_variables: Vec::new(),
                },
                &sort,
            )
            .unwrap()
        };
        let located = condition(Some(RuleOrigin {
            source: Some("Source(test.k)".into()),
            location: Some("Location(7,3,7,20)".into()),
            sentence: Some(("MAIN".into(), 4)),
        }));
        let value = serde_json::to_value(&located).unwrap();
        assert_eq!(
            value["origin"],
            serde_json::json!({
                "source": "Source(test.k)",
                "location": "Location(7,3,7,20)",
                "sentence": {"module": "MAIN", "index": 4}
            })
        );
        assert_eq!(
            serde_json::to_value(
                serde_json::from_value::<BackendDiagnosticOutput>(value.clone()).unwrap()
            )
            .unwrap(),
            value
        );
        let unlocated = serde_json::to_value(condition(None)).unwrap();
        assert!(unlocated.get("origin").is_none(), "{unlocated}");
        let unplaced = serde_json::to_value(CompiledRuleOriginOutput::from(&RuleOrigin {
            source: None,
            location: None,
            sentence: None,
        }))
        .unwrap();
        assert_eq!(
            unplaced,
            serde_json::json!({"source": null, "location": null})
        );
        for source in [
            include_str!("../../../k-rust-napi/typescript/index.ts"),
            include_str!("../../../k-rust-wasm/typescript/index.ts"),
        ] {
            let interface = |name: &str| -> String {
                source
                    .split_once(&format!("export interface {name} {{"))
                    .unwrap_or_else(|| panic!("no {name} interface"))
                    .1
                    .split_once('}')
                    .unwrap()
                    .0
                    .split_whitespace()
                    .collect()
            };
            assert!(interface("RuleOrigin").contains("sentence?:RuleSentence"));
            let sentence = interface("RuleSentence");
            assert!(sentence.contains("module:string") && sentence.contains("index:number"));
        }
        assert_typescript_variant_fields(
            "BackendDiagnostic",
            "undecided-condition",
            &["ruleId", "origin?", "reason", "predicates", "ruleVariables"],
        );
    }

    /// A rule condition decided unsimplified names its rule's first written sentence as an
    /// undecided condition does, so rules that share the id `UNKNOWN` are told apart; the field
    /// is omitted when the backend has no sentence for the rule.
    #[test]
    fn rule_condition_diagnostics_name_their_rules_first_sentence_on_the_wire() {
        use k_rust_backend::{rule::RuleOrigin, simplify::SimplificationError};

        let sort = Sort::simple("SortS");
        let origin = RuleOrigin {
            source: Some("Source(test.k)".into()),
            location: Some("Location(7,3,7,20)".into()),
            sentence: Some(("MAIN".into(), 4)),
        };
        let unsimplified: fn(Option<RuleOrigin>) -> BackendDiagnostic =
            |origin| BackendDiagnostic::RuleConditionUnsimplified {
                rule_id: "UNKNOWN".into(),
                origin,
                limit: 3,
            };
        let failed: fn(Option<RuleOrigin>) -> BackendDiagnostic =
            |origin| BackendDiagnostic::RuleConditionFailed {
                rule_id: "UNKNOWN".into(),
                origin,
                failure: SimplificationError::DisjunctiveResult {
                    rule_id: "or-equation".into(),
                    alternatives: 2,
                },
            };
        for diagnostic in [unsimplified, failed] {
            let located =
                diagnostic_output::<KorePattern>(diagnostic(Some(origin.clone())), &sort).unwrap();
            let value = serde_json::to_value(&located).unwrap();
            assert_eq!(
                value["origin"],
                serde_json::json!({
                    "source": "Source(test.k)",
                    "location": "Location(7,3,7,20)",
                    "sentence": {"module": "MAIN", "index": 4}
                })
            );
            assert_eq!(
                serde_json::to_value(
                    serde_json::from_value::<BackendDiagnosticOutput>(value.clone()).unwrap()
                )
                .unwrap(),
                value
            );
            let unlocated = serde_json::to_value(
                diagnostic_output::<KorePattern>(diagnostic(None), &sort).unwrap(),
            )
            .unwrap();
            assert!(unlocated.get("origin").is_none(), "{unlocated}");
        }
        assert_typescript_variant_fields(
            "BackendDiagnostic",
            "rule-condition-unsimplified",
            &["ruleId", "origin?", "limit"],
        );
        assert_typescript_variant_fields(
            "BackendDiagnostic",
            "rule-condition-failed",
            &["ruleId", "origin?", "failure"],
        );
    }

    /// A mark of an open value is written with its hook and class name and read back.
    #[test]
    fn an_implementation_chosen_value_round_trips_on_the_wire() {
        let sort = Sort::simple("SortS");
        let output = diagnostic_output::<KorePattern>(
            BackendDiagnostic::ImplementationChosenValue {
                hook: "MAP.keys_list".into(),
                class: k_rust_backend::builtin::ChosenClass::Order,
            },
            &sort,
        )
        .unwrap();
        let value = serde_json::to_value(&output).unwrap();
        assert_eq!(
            value,
            serde_json::json!({
                "kind": "implementation-chosen-value",
                "hook": "MAP.keys_list",
                "class": "order",
                "row": "collection-member-order"
            })
        );
        assert_eq!(
            serde_json::to_value(
                serde_json::from_value::<BackendDiagnosticOutput>(value.clone()).unwrap()
            )
            .unwrap(),
            value
        );
        // A mark of a hook the shared row set has no row for writes none, and a mark written
        // without one reads back as written.
        let unrowed = serde_json::to_value(
            diagnostic_output::<KorePattern>(
                BackendDiagnostic::ImplementationChosenValue {
                    hook: "MYHOOKS.off".into(),
                    class: k_rust_backend::builtin::ChosenClass::OutsideDomain,
                },
                &sort,
            )
            .unwrap(),
        )
        .unwrap();
        assert_eq!(
            unrowed,
            serde_json::json!({
                "kind": "implementation-chosen-value",
                "hook": "MYHOOKS.off",
                "class": "outside-domain"
            })
        );
        assert_eq!(
            serde_json::to_value(
                serde_json::from_value::<BackendDiagnosticOutput>(unrowed.clone()).unwrap()
            )
            .unwrap(),
            unrowed
        );
        assert_typescript_variant_fields(
            "BackendDiagnostic",
            "implementation-chosen-value",
            &["hook", "class", "row?"],
        );
    }

    /// A contradicted claim is written with its kind, the contradicted total's fields (or a
    /// contradicted preserves-definedness or ceil equation, without `symbol` or `kLabel`), the
    /// observing rule and
    /// `ground`, read back, and declared alike in both TypeScript files, as a diagnostic and as
    /// the result's record: a union on `claim`, so that `symbol` stays required for `total`.
    #[test]
    fn a_contradicted_claim_round_trips_on_the_wire() {
        let output = BackendDiagnosticOutput::<Value>::ContradictedClaim(ContradictedClaimOutput {
            claim: ContradictedClaimKind::Total,
            symbol: Some("Lbltd".into()),
            k_label: Some("td".into()),
            rule_id: "eq".into(),
            rule_label: Some("MAIN.tdeq".into()),
            origin: None,
            application: serde_json::json!({"tag": "App"}),
            undefined: serde_json::json!({"tag": "DV"}),
            rewrite_rule_id: Some("r".into()),
            rewrite_rule_label: Some("MAIN.r".into()),
            rewrite_rule_origin: None,
            ground: true,
            observed_in: ObservedInOutput::Run,
            tie: None,
            withheld_claim: false,
            axiom: false,
            one_value: Some(OneValueFactsOutput {
                written_sentence: true,
                by_condition: true,
                ..OneValueFactsOutput::default()
            }),
        });
        let value = serde_json::to_value(&output).unwrap();
        assert_eq!(
            value,
            serde_json::json!({
                "kind": "contradicted-claim",
                "claim": "total",
                "symbol": "Lbltd",
                "kLabel": "td",
                "ruleId": "eq",
                "ruleLabel": "MAIN.tdeq",
                "application": {"tag": "App"},
                "undefined": {"tag": "DV"},
                "rewriteRuleId": "r",
                "rewriteRuleLabel": "MAIN.r",
                "ground": true,
                "observedIn": "run",
                "oneValue": {
                    "totalAttribute": false,
                    "writtenSentence": true,
                    "functionalAxiom": false,
                    "byCondition": true
                }
            })
        );
        assert_eq!(
            serde_json::from_value::<BackendDiagnosticOutput>(value.clone()).unwrap(),
            output
        );
        // An unknown field is refused, as for every diagnostic.
        let mut unknown = value;
        unknown["extra"] = serde_json::json!(1);
        assert!(serde_json::from_value::<BackendDiagnosticOutput>(unknown).is_err());
        // A preserves-definedness record has no `symbol` and no `kLabel`, and reads back.
        let preservation =
            BackendDiagnosticOutput::<Value>::ContradictedClaim(ContradictedClaimOutput {
                claim: ContradictedClaimKind::PreservesDefinedness,
                symbol: None,
                k_label: None,
                rule_id: "pd".into(),
                rule_label: Some("MAIN.pd".into()),
                origin: None,
                application: serde_json::json!({"tag": "App"}),
                undefined: serde_json::json!({"tag": "App"}),
                rewrite_rule_id: Some("pd".into()),
                rewrite_rule_label: Some("MAIN.pd".into()),
                rewrite_rule_origin: None,
                ground: false,
                observed_in: ObservedInOutput::Run,
                tie: None,
                withheld_claim: false,
                axiom: false,
                one_value: None,
            });
        let preservation_value = serde_json::to_value(&preservation).unwrap();
        assert_eq!(
            preservation_value,
            serde_json::json!({
                "kind": "contradicted-claim",
                "claim": "preserves-definedness",
                "ruleId": "pd",
                "ruleLabel": "MAIN.pd",
                "application": {"tag": "App"},
                "undefined": {"tag": "App"},
                "rewriteRuleId": "pd",
                "rewriteRuleLabel": "MAIN.pd",
                "ground": false,
                "observedIn": "run"
            })
        );
        assert!(preservation_value.get("symbol").is_none());
        assert_eq!(
            serde_json::from_value::<BackendDiagnosticOutput>(preservation_value).unwrap(),
            preservation
        );
        // A ceil-equation record has no `symbol` and no `kLabel` either, and reads back.
        let ceil = BackendDiagnosticOutput::<Value>::ContradictedClaim(ContradictedClaimOutput {
            claim: ContradictedClaimKind::CeilEquation,
            symbol: None,
            k_label: None,
            rule_id: "ceil-g".into(),
            rule_label: Some("MAIN.ceil-g".into()),
            origin: None,
            application: serde_json::json!({"tag": "App"}),
            undefined: serde_json::json!({"tag": "App"}),
            rewrite_rule_id: Some("r".into()),
            rewrite_rule_label: Some("MAIN.r".into()),
            rewrite_rule_origin: None,
            ground: true,
            observed_in: ObservedInOutput::Run,
            tie: None,
            withheld_claim: false,
            axiom: true,
            one_value: None,
        });
        let ceil_value = serde_json::to_value(&ceil).unwrap();
        // An axiom's record carries the mark (`axiom`), which reads back.
        assert_eq!(
            ceil_value,
            serde_json::json!({
                "kind": "contradicted-claim",
                "claim": "ceil-equation",
                "ruleId": "ceil-g",
                "ruleLabel": "MAIN.ceil-g",
                "application": {"tag": "App"},
                "undefined": {"tag": "App"},
                "rewriteRuleId": "r",
                "rewriteRuleLabel": "MAIN.r",
                "ground": true,
                "observedIn": "run",
                "axiom": true
            })
        );
        assert_eq!(
            serde_json::from_value::<BackendDiagnosticOutput>(ceil_value).unwrap(),
            ceil
        );
        // Both TypeScript files declare the variant as the record's union, each kind with its
        // own fields and the shared ones.
        for source in [
            include_str!("../../../k-rust-napi/typescript/index.ts"),
            include_str!("../../../k-rust-wasm/typescript/index.ts"),
        ] {
            let compact: String = source.split_whitespace().collect();
            assert!(compact.contains("|({kind:'contradicted-claim'}&ContradictedClaim)"));
            assert!(compact.contains(
                "exporttypeContradictedClaim=\
                 |({claim:'total';symbol:string;kLabel?:string}&ContradictedClaimFields)\
                 |({claim:'preserves-definedness'}&ContradictedClaimFields)\
                 |({claim:'ceil-equation'}&ContradictedClaimFields)\
                 |({claim:'equation-tie';tie:ContradictedTie}&ContradictedClaimFields)\
                 |({claim:'owise-tie';tie:ContradictedTie}&ContradictedClaimFields)"
            ));
            assert!(compact.contains(
                "exportinterfaceContradictedTie{otherRuleId:stringotherRuleLabel?:string\
                 otherOrigin?:RuleOriginvalues:Kore[]}"
            ));
            let shared = compact
                .split_once("exportinterfaceContradictedClaimFields{")
                .unwrap()
                .1
                .split_once('}')
                .unwrap()
                .0;
            for field in [
                "ruleId:",
                "ruleLabel?:",
                "origin?:",
                "application:",
                "undefined:",
                "rewriteRuleId?:",
                "rewriteRuleLabel?:",
                "rewriteRuleOrigin?:",
                "ground:",
                "observedIn:",
                "axiom?:",
            ] {
                assert!(
                    shared.contains(field),
                    "ContradictedClaimFields lacks {field}"
                );
            }
        }
        // The claim kinds' words.
        for (kind, word) in [
            (ContradictedClaimKind::Total, "total"),
            (
                ContradictedClaimKind::PreservesDefinedness,
                "preserves-definedness",
            ),
            (ContradictedClaimKind::CeilEquation, "ceil-equation"),
            (ContradictedClaimKind::EquationTie, "equation-tie"),
            (ContradictedClaimKind::OwiseTie, "owise-tie"),
        ] {
            assert_eq!(serde_json::to_value(kind).unwrap(), word);
        }
        // Where a record was observed is one of two words.
        for (observed_in, word) in [
            (ObservedInOutput::Load, "load"),
            (ObservedInOutput::Run, "run"),
        ] {
            assert_eq!(serde_json::to_value(observed_in).unwrap(), word);
        }
    }

    #[test]
    fn instantiation_failure_preserves_rule_and_missing_variables_on_the_wire() {
        let sort = Sort::simple("SortS");
        let variable = k_rust_backend::term::Variable::new("Rule#E", sort);
        let failure = indeterminate_failure_output::<KorePattern>(
            IndeterminateReason::Instantiation {
                rule_id: "heat".into(),
                missing_variables: [variable.clone()].into_iter().collect(),
            },
            &sort,
        )
        .unwrap();
        let value = serde_json::to_value(&failure).unwrap();
        assert_eq!(value["kind"], "instantiation");
        assert_eq!(value["rule"], "heat");
        assert_eq!(
            value["missingVariables"],
            serde_json::json!([encode_variable::<KorePattern>(&variable).unwrap()])
        );
        assert!(value.get("missing_variables").is_none());
        assert_typescript_variant_fields(
            "SearchFailure",
            "instantiation",
            &["rule", "missingVariables"],
        );
        assert_eq!(
            serde_json::to_value(
                serde_json::from_value::<SearchFailureOutput>(value.clone()).unwrap()
            )
            .unwrap(),
            value
        );
    }

    /// Answers every condition query as undecided, cancelling the request while it answers.
    struct CancellingSolver(k_rust_backend::stop::CancellationToken);

    impl k_rust_backend::smt::SmtSolver for CancellingSolver {
        fn is_sat(
            &self,
            _predicates: &[k_rust_backend::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            self.0.cancel();
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            _known: &[k_rust_backend::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[k_rust_backend::rule::Predicate],
        ) -> Stoppable<Result<k_rust_backend::smt::Validity, SmtError>> {
            self.0.cancel();
            Ok(Ok(k_rust_backend::smt::Validity::Contingent))
        }
    }

    #[test]
    fn search_reports_a_cancellation_observed_by_a_hook_as_cancelled_on_the_wire() {
        // Simplifying `checked(X)` asks the solver about `0 <Int X`; the solver cancels the
        // request, and the enclosing `add` hook is the first point that observes it.
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortS{} []
                symbol pair{}(SortInt{}, SortInt{}) : SortS{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                symbol checked{}(SortInt{}) : SortInt{} [function{}(), total{}()]
                hooked-symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
                hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
                axiom{R} \implies{R}(
                    \and{R}(
                        \equals{SortBool{}, R}(
                            lt{}(\dv{SortInt{}}("0"), X:SortInt{}),
                            \dv{SortBool{}}("true")
                        ),
                        \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())
                    ),
                    \equals{SortInt{}, R}(
                        checked{}(X0:SortInt{}),
                        \and{SortInt{}}(X:SortInt{}, \top{SortInt{}}())
                    )
                ) [label{}("checked")]
            endmodule []"#,
        )
        .unwrap();
        let definition =
            k_rust_backend::definition::BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let initial = definition
            .admit_unverified(
                &k_rust_kore::kore::parser::parse_pattern(
                    r#"pair{}(add{}(checked{}(X:SortInt{}), \dv{SortInt{}}("1")), \dv{SortInt{}}("0"))"#,
                )
                .unwrap(),
                &[],
            )
            .internalize_pattern()
            .unwrap();
        let token = k_rust_backend::stop::CancellationToken::new();
        let solver = CancellingSolver(token.clone());

        let result = token.scope(|| {
            k_rust_backend::search::search_graph_with_solver(
                &definition,
                initial,
                k_rust_backend::search::SearchOptions::default(),
                &solver,
            )
        });
        let response = serde_json::to_value(
            search_response::<KorePattern>(&definition, result, BACKEND_SCHEMA_VERSION).unwrap(),
        )
        .unwrap();

        assert_eq!(response["states"], serde_json::json!([]), "{response:#}");
        let incomplete = response["incomplete"].as_array().unwrap();
        assert_eq!(incomplete.len(), 1, "{response:#}");
        assert_eq!(incomplete[0]["kind"], "cancelled", "{response:#}");
    }

    /// Cancels the request during its first query and polls for a stop before answering, as a
    /// solver polls before each attempt, so under the cancelled request that query and every
    /// later one return the cancellation's stop.
    struct CancelledSolver(k_rust_backend::stop::CancellationToken);

    impl k_rust_backend::smt::SmtSolver for CancelledSolver {
        fn is_sat(
            &self,
            _predicates: &[k_rust_backend::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            self.0.cancel();
            k_rust_backend::stop::check()?;
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            _known: &[k_rust_backend::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[k_rust_backend::rule::Predicate],
        ) -> Stoppable<Result<k_rust_backend::smt::Validity, SmtError>> {
            self.0.cancel();
            k_rust_backend::stop::check()?;
            Ok(Ok(k_rust_backend::smt::Validity::Contingent))
        }
    }

    #[test]
    fn search_reports_a_cancellation_observed_by_the_solver_as_cancelled_on_the_wire() {
        // `wrap(Y)` meets the condition `Y == "expected"`; the solver deciding it is the first
        // point that observes the cancellation, so the condition is undecided only because of it.
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                symbol wrap{}(SortS{}) : SortS{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        wrap{}(X:SortS{}),
                        \equals{SortS{}, SortS{}}(X:SortS{}, \dv{SortS{}}("expected"))
                    ),
                    \dv{SortS{}}("done")
                ) [label{}("guarded")]
            endmodule []"#,
        )
        .unwrap();
        let definition =
            k_rust_backend::definition::BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let initial = definition
            .admit_unverified(
                &k_rust_kore::kore::parser::parse_pattern("wrap{}(Y:SortS{})").unwrap(),
                &[],
            )
            .internalize_pattern()
            .unwrap();
        let token = k_rust_backend::stop::CancellationToken::new();
        let solver = CancelledSolver(token.clone());

        let result = token.scope(|| {
            k_rust_backend::search::search_graph_with_solver(
                &definition,
                initial,
                k_rust_backend::search::SearchOptions::default(),
                &solver,
            )
        });
        let response = serde_json::to_value(
            search_response::<KorePattern>(&definition, result, BACKEND_SCHEMA_VERSION).unwrap(),
        )
        .unwrap();

        assert_eq!(response["states"], serde_json::json!([]), "{response:#}");
        let incomplete = response["incomplete"].as_array().unwrap();
        assert_eq!(incomplete.len(), 1, "{response:#}");
        assert_eq!(incomplete[0]["kind"], "cancelled", "{response:#}");
    }

    #[test]
    fn interruption_kinds_are_not_search_failure_wire_kinds() {
        for failure in [
            serde_json::json!({ "kind": "cancelled" }),
            serde_json::json!({ "kind": "builtin", "error": { "kind": "interrupted" } }),
        ] {
            assert!(
                serde_json::from_value::<SearchFailureOutput>(failure.clone()).is_err(),
                "{failure}"
            );
        }
    }

    /// A search entry whose state stopped under a failed solver prelude is the search's error,
    /// and that error keeps the cause. The operation boundary of the Z3 build would put the
    /// same cause in place of a text error, so only this direct call observes the entry itself.
    #[test]
    fn a_state_stopped_by_a_failed_prelude_is_an_error_that_keeps_its_cause() {
        let definition = r#"[]
module TEST
  sort SortK{} []
  symbol value{}() : SortK{} [constructor{}()]
endmodule []"#;
        let mut backend =
            super::super::Backend::new(definition, "TEST", super::super::BackendOptions::DEFAULT)
                .unwrap();
        let pattern = backend
            .internalize_executable(
                None,
                &k_rust_kore::kore::parser::parse_pattern("value{}()").unwrap(),
            )
            .unwrap()
            .0
            .remove(0);
        let state = SearchState {
            pattern,
            depth: 0,
            trace: Vec::new(),
            branch: Vec::new(),
            observations: Vec::new(),
            diagnostics: Vec::new(),
            written: Vec::new(),
        };
        let syntax = k_rust_kore::kore::parser::parse_definition(definition).unwrap();
        let definition =
            k_rust_backend::definition::BackendDefinition::internalize(&syntax, "TEST").unwrap();
        let cause = StopCause::SolverPrelude(k_rust_backend::stop::PreludeFailure::Inconsistent);
        let error =
            stopped_search_output::<KorePattern>(&definition, state, cause.clone()).unwrap_err();
        assert_eq!(error.stop_cause(), Some(&cause));
        assert_eq!(error.to_string(), cause.to_string());
    }

    /// A stop at one open point writes its parameter under `parameter`, as every stop has, and no
    /// `parameters`; one open at several points together writes their names under `parameters`,
    /// in the registry's row order, and no `parameter`, since it is at no one of them. The RPC
    /// members (`open-point`, `open-points`) part the same way, and both TypeScript files declare
    /// the two shapes.
    #[test]
    fn an_open_point_failure_names_one_point_or_lists_several() {
        use k_rust_backend::open_point::{OpenPoint, OpenPoints, PARAMETERS};
        use serde_json::json;
        let (a, b) = (
            OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
            OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
        );
        let row = |point: &OpenPoint| {
            PARAMETERS
                .iter()
                .position(|row| row.name == point.parameter_name())
                .expect("a registry row")
        };
        let mut ordered = [a, b];
        ordered.sort_by_key(row);
        let names = ordered.map(OpenPoint::parameter_name);
        let both = OpenPoints::of([b, a]).expect("two points");

        let one = open_point_failure::<Value>(a.into(), Some("r".to_owned()), None, None);
        let one_value = serde_json::to_value(&one).unwrap();
        assert_eq!(
            one_value,
            json!({"kind": "open-point", "parameter": a.parameter_name(), "rule": "r"})
        );
        assert_eq!(
            serde_json::from_value::<SearchFailureOutput>(one_value).unwrap(),
            one
        );
        let several = open_point_failure::<Value>(both, None, None, None);
        let several_value = serde_json::to_value(&several).unwrap();
        assert_eq!(
            several_value,
            json!({"kind": "open-point", "parameters": names, "pointsKind": "alternatives"})
        );
        assert_eq!(
            serde_json::from_value::<SearchFailureOutput>(several_value).unwrap(),
            several
        );
        // The same points as a joint stop write their kind, and so does a conditional stop (a
        // point and one that bears under it), each read back as written.
        let hook = OpenPoint::HOOK_AT_DECLARED_SORT;
        let blocks = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        for (points, listed, kind) in [
            (OpenPoints::joint([b, a]).unwrap(), names.to_vec(), "joint"),
            (
                OpenPoints::joint([blocks, hook]).unwrap(),
                vec![hook.parameter_name(), blocks.parameter_name()],
                "conditional",
            ),
        ] {
            let failure = open_point_failure::<Value>(points, None, None, None);
            let value = serde_json::to_value(&failure).unwrap();
            assert_eq!(
                value,
                json!({"kind": "open-point", "parameters": listed, "pointsKind": kind})
            );
            assert_eq!(
                serde_json::from_value::<SearchFailureOutput>(value).unwrap(),
                failure
            );
        }

        assert_eq!(
            OpenPointNames::of(a.into()).member("open-point", "open-points"),
            ("open-point", json!(a.parameter_name()))
        );
        assert_eq!(
            OpenPointNames::of(both).member("open-point", "open-points"),
            ("open-points", json!(names))
        );
        let SearchFailureOutput::OpenPoint {
            parameter,
            parameters,
            ..
        } = &several
        else {
            unreachable!("an open-point failure")
        };
        assert_eq!(
            OpenPointNames::read(parameter.as_ref(), parameters.as_ref()),
            names
        );

        for source in [
            include_str!("../../../k-rust-napi/typescript/index.ts"),
            include_str!("../../../k-rust-wasm/typescript/index.ts"),
        ] {
            let compact: String = source.split_whitespace().collect();
            assert!(compact.contains(
                "|({kind:'open-point';rule?:string;term?:Kore;at?:'end'}\
                 &({parameter:string}|{parameters:string[];pointsKind:OpenPointsKind}))"
            ));
            assert!(
                compact.contains("exporttypeOpenPointsKind='alternatives'|'joint'|'conditional'")
            );
            assert!(compact.contains("openPoint?:string"));
            assert!(compact.contains("openPoints?:string[]"));
            assert!(compact.contains("openPointsKind?:OpenPointsKind"));
        }
    }

    /// An `open-point` failure reads only with exactly one of `parameter` and `parameters`: with
    /// both it would be at one point and at several, with neither it names no point, and a
    /// `parameters` of fewer than two names is no writing of a set (a set of one is written under
    /// `parameter`). Each refusal names its cause; the contrast, each key alone, reads.
    #[test]
    fn an_open_point_failure_reads_only_with_exactly_one_key() {
        use serde_json::json;
        let read = |value: Value| serde_json::from_value::<SearchFailureOutput>(value);
        assert!(read(json!({"kind": "open-point", "parameter": "p"})).is_ok());
        assert!(
            read(json!({"kind": "open-point", "parameters": ["p", "q"], "pointsKind": "joint"}))
                .is_ok()
        );
        for (value, because) in [
            (
                json!({"kind": "open-point", "parameters": ["p", "q"]}),
                "a stop at several points has no `pointsKind`",
            ),
            (
                json!({"kind": "open-point", "parameter": "p", "pointsKind": "joint"}),
                "`pointsKind` is `joint` at one point",
            ),
            (
                json!({"kind": "open-point", "parameter": "p", "parameters": ["p", "q"]}),
                "both `parameter` and `parameters` are present",
            ),
            (
                json!({"kind": "open-point", "rule": "r"}),
                "has neither `parameter` nor `parameters`",
            ),
            (
                json!({"kind": "open-point", "parameters": ["p"]}),
                "`parameters` names 1 point(s)",
            ),
            (
                json!({"kind": "open-point", "parameters": []}),
                "`parameters` names 0 point(s)",
            ),
        ] {
            let error = read(value.clone()).unwrap_err().to_string();
            assert!(error.contains(because), "{value}: {error}");
        }
        // The other kinds read as before.
        assert_eq!(
            read(json!({"kind": "stack-exhausted"})).unwrap(),
            SearchFailureOutput::StackExhausted
        );
    }
}
