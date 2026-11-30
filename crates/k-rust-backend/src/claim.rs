//! Internalization of modal reachability claims.

use std::collections::BTreeSet;

use k_rust_kore::kore::ast as kore;
use k_rust_kore::names::KoreAttribute;

use crate::{
    definition::{
        BackendDefinition, DefinitionError, PendingAxiom, UnlicensedInjectionSite,
        UnstatedDefinedness,
    },
    rewrite::Pattern,
    rule::{
        ConditionSlot, PredicateReading, RequiresReads, RuleAttributes, RulePatternError,
        condition_slot_reads, internalize_side, term_disjuncts,
    },
    term::Variable,
};

const ONE_PATH_MODALITY: &str = "weakExistsFinally";
const ALL_PATH_MODALITY: &str = "weakAlwaysFinally";

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ReachabilityMode {
    OnePath,
    AllPath,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClaimAttributes {
    pub label: Option<String>,
    pub unique_id: String,
    pub trusted: bool,
    pub source: Option<String>,
    pub location: Option<String>,
    /// The position of the claim sentence among the definition's claims. A sentence whose
    /// left-hand side is a disjunction is one claim per disjunct, all with its position; no two
    /// sentences share one, whatever their attributes say (a claim written in KORE may carry no
    /// unique id, no origin, or another claim's label).
    pub sentence: usize,
}

/// A modal reachability claim `lhs => rhs`, one per disjunct of its sentence's left-hand side.
///
/// The constraints of `lhs` and of every pattern of `rhs` are the claim author's statement about
/// the claim's instances, read with their matching-logic meaning: a Boolean atom `b` means
/// `\equals(b, true)`, which is `\bottom` wherever a term of `b` is undefined, and an equality of
/// two terms holds where both denote the same element or both denote nothing. They are stored in
/// definedness-explicit form (`with_explicit_definedness`), an equivalent list in which a
/// solver that reads a partial operation as total answers as that meaning does, so the claim
/// keeps one meaning as the initial state of its own proof, as a destination, and as an applied
/// circularity or trusted lemma. A claim whose constraints have no such form keeps them as
/// written and carries the reason in `unstated`; it is not proven ([`crate::proof::ProofError`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReachabilityClaim {
    pub lhs: Pattern,
    pub rhs: Vec<Pattern>,
    pub existentials: BTreeSet<Variable>,
    pub mode: ReachabilityMode,
    pub attributes: ClaimAttributes,
    /// Why the claim's constraints have no definedness-explicit form, when they have none.
    pub unstated: Option<UnstatedDefinedness>,
    /// The machine-integer literals the claim holds whose width cannot hold them, as written
    /// (`crate::literal`, the parameter mint-literal-out-of-range): the claim states one
    /// configuration per reading of them, so a proof in default reading mode takes the reading
    /// `residue` and records it, and one in strict mode answers
    /// `open(mint-literal-out-of-range)` (`crate::proof::prove_claim`).
    pub open_literals: Vec<std::sync::Arc<str>>,
    /// The registry rows the claim's `requires` reads (`crate::rule::RequiresReads`): its
    /// condition slot, the first argument of the left-hand side's root `\and`, holding the
    /// encoding `\equals{Bool, S}(P, true)` with `P` not a term, which the load reads as "`P`
    /// holds" (`can-evaluate-to-true` of `requires-predicate-at-bool` or
    /// `requires-of-several-values-or`) where the written equality states that `P` denotes `true`
    /// alone. The `requires` selects the claim's instances, so its proof takes these readings at
    /// its start: a proof in default reading mode records them, one in strict mode answers
    /// `open(<parameter>)` without a step (`crate::proof::prove_claim`), and a circularity or
    /// trusted lemma reading them applies only in default mode, which records them where it may
    /// apply. Of an encoding in a positive position only a `proven` answer would hold as written
    /// too (the written claim has no more instances); every other answer, and an application, rests
    /// on the rows, and the proof lists them whatever it answers. Empty where the claim's
    /// reading refused a predicate (its sides then read no slot); a claim marked
    /// [`Self::unstated`] is never proven or applied, so nothing reads them there.
    pub requires_reads: crate::rule::RequiresReads,
    /// The registry rows the claim's `ensures` read, as [`Self::requires_reads`] for its
    /// `requires`: the condition slot of each right-hand disjunct, the last argument of its root
    /// `\and`, the union over the disjuncts. The `ensures` states the destination, so an answer
    /// rests on these rows where it rests on the destination
    /// (`crate::proof::prove_claim`): a leaf found to reach it (`proven`, a trusted claim's
    /// leaf) rests on every row read, since the slot's reading holds wherever `true` is among
    /// `P`'s values and the written equality only where `P` denotes `true` alone; a stuck leaf
    /// found not to reach it rests on them only for an encoding in a position that is not
    /// positive ([`crate::rule::RequiresReads::decision_rests_on_rows`]). There a default-mode
    /// proof records the readings and a strict one leaves each such leaf `open(<parameter>)`.
    /// A circularity or trusted lemma whose `ensures` reads a row, which states what applying it
    /// gives, applies only in default mode, as for [`Self::requires_reads`].
    pub ensures_reads: crate::rule::RequiresReads,
    /// The readings of KCore's open parameters the frontend took in writing the claim's KORE,
    /// as the claim's [`KoreAttribute::ClaimReadings`] lists them, in its order: points of the K
    /// text that the KORE no longer shows (the modality of a claim with no path attribute,
    /// `claim-without-path-attribute`). The claim's sentence is what the K text states under
    /// them only, so its proof rests on them from its start, as on its out-of-range literals: a
    /// proof in default reading mode takes each its parameter's choice admits and records it,
    /// one in strict mode answers `open(<parameter>)` at the claim's left-hand side without a
    /// step (`crate::proof::prove_claim`), and a circularity or trusted lemma carrying them
    /// applies only where the proof's scope takes them, which records them there. Empty for a
    /// claim without the attribute: a KORE claim written without it states what it writes.
    pub frontend_readings: Vec<crate::open_point::ParameterReading>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClaimError {
    MalformedModality {
        modality: String,
        argument_count: usize,
    },
    MissingRightHandSide,
    /// The claim's [`KoreAttribute::ClaimReadings`] is not a list of string pairs each naming a
    /// registry parameter and one of its readings, so what the claim rests on is unknown.
    MalformedReadings(String),
}

/// What is wrong with a reachability claim, in terms of what the claim states.
impl std::fmt::Display for ClaimError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MalformedModality {
                modality,
                argument_count,
            } => write!(
                formatter,
                "the modality {modality} is applied to {argument_count} arguments, and it takes \
                 one, the claim's right-hand side"
            ),
            Self::MissingRightHandSide => formatter.write_str(
                "the claim's right-hand side has no disjunct, so it states no configuration to reach",
            ),
            Self::MalformedReadings(problem) => write!(
                formatter,
                "the claim's {} attribute does not list registry readings: {problem}",
                KoreAttribute::ClaimReadings.as_str()
            ),
        }
    }
}

/// The readings `attributes`' [`KoreAttribute::ClaimReadings`] lists
/// ([`ReachabilityClaim::frontend_readings`]): string arguments in pairs, the name of a registry
/// row a list may carry, a parameter or a frontend row ([`crate::open_point::Parameter::listed`]),
/// and one of its entry's readings at its point.
/// None without the attribute; an error where it is written twice or any pair names no such
/// reading.
fn frontend_readings(
    attributes: &kore::Attributes,
) -> Result<Vec<crate::open_point::ParameterReading>, ClaimError> {
    let mut lists = attributes.0.iter().filter_map(|attribute| match attribute {
        kore::Pattern::Application { symbol, arguments }
            if symbol.name == KoreAttribute::ClaimReadings.as_str() =>
        {
            Some(arguments)
        }
        _ => None,
    });
    let Some(arguments) = lists.next() else {
        return Ok(Vec::new());
    };
    if lists.next().is_some() {
        return Err(ClaimError::MalformedReadings("it is written twice".into()));
    }
    fn text(argument: &kore::Pattern) -> Result<&str, ClaimError> {
        match argument {
            kore::Pattern::String(text) => text
                .as_utf8()
                .map_err(|_| ClaimError::MalformedReadings("an argument is not UTF-8".into())),
            _ => Err(ClaimError::MalformedReadings(
                "an argument is not a string".into(),
            )),
        }
    }
    let (pairs, remainder) = arguments.as_chunks::<2>();
    if !remainder.is_empty() {
        return Err(ClaimError::MalformedReadings(
            "its arguments are not in pairs".into(),
        ));
    }
    pairs
        .iter()
        .map(|[parameter, reading]| {
            let (name, reading) = (text(parameter)?, text(reading)?);
            let parameter = crate::open_point::Parameter::listed(name).ok_or_else(|| {
                ClaimError::MalformedReadings(format!("{name} is no registry parameter"))
            })?;
            let reading = parameter
                .readings
                .iter()
                .find(|known| **known == reading)
                .ok_or_else(|| {
                    ClaimError::MalformedReadings(format!("{reading} is no reading of {name}"))
                })?;
            Ok(crate::open_point::ParameterReading {
                parameter: parameter.name,
                reading,
            })
        })
        .collect()
}

pub(crate) fn internalize_reachability_claim(
    definition: &BackendDefinition,
    sentence: usize,
    claim: &PendingAxiom,
) -> Result<Vec<ReachabilityClaim>, DefinitionError> {
    let kore::Pattern::Implies { left, right, .. } = &claim.pattern else {
        return Ok(Vec::new());
    };
    let kore::Pattern::Application { symbol, arguments } = right.as_ref() else {
        return Ok(Vec::new());
    };
    let mode = match symbol.name.as_str() {
        ONE_PATH_MODALITY => ReachabilityMode::OnePath,
        ALL_PATH_MODALITY => ReachabilityMode::AllPath,
        _ => return Ok(Vec::new()),
    };
    let [right] = arguments.as_slice() else {
        return Err(DefinitionError::Claim(ClaimError::MalformedModality {
            modality: symbol.name.clone(),
            argument_count: arguments.len(),
        }));
    };

    let (right, existential_syntax) = extract_existentials(right);
    let existentials = existential_syntax
        .into_iter()
        .map(|variable| definition.internalize_variable(variable, &claim.parameters))
        .collect::<Result<BTreeSet<_>, DefinitionError>>()?;
    // A claim's predicates are read as an axiom's are: as written, but for the frontend's
    // condition slots, the `requires` before the left-hand side's configuration and the
    // `ensures` after the right-hand side's. A claim with a predicate that reading refuses has
    // no faithful reading, so it is refused alone, as unstated, and keeps its sides as the
    // reading without refusals gives them; the definition and its other claims load.
    // A literal whose element the definition leaves open makes the claim one per element, and no
    // proof decides them all: the claim is refused, with the first such literal read
    // (`crate::literal`), unless its reading already refused it.
    let (sides, open_literals) = crate::literal::recording(|| {
        Ok::<_, DefinitionError>(
            match claim_sides(
                definition,
                &claim.parameters,
                left,
                right,
                PredicateReading::Written,
            ) {
                Ok((lhs, rhs)) => (None, lhs, rhs),
                Err(error) => {
                    let Some(refusal) = refused_reading(&error) else {
                        return Err(error);
                    };
                    let (lhs, rhs) = claim_sides(
                        definition,
                        &claim.parameters,
                        left,
                        right,
                        PredicateReading::Unchecked,
                    )?;
                    (Some(refusal), lhs, rhs)
                }
            },
        )
    });
    let (unstated, lhs, (rhs, ensures_reads)) = sides?;
    let unstated = unstated.or_else(|| {
        let terms = lhs.iter().map(|(side, _)| side.clone()).collect::<Vec<_>>();
        set_variable(&terms, &rhs, &existentials)
    });
    if rhs.is_empty() {
        return Err(DefinitionError::Claim(ClaimError::MissingRightHandSide));
    }
    let parsed_attributes =
        RuleAttributes::parse(&claim.attributes).map_err(DefinitionError::Axiom)?;
    // A claim resting on a reading the frontend took of its K text (`kRustAxiomReadings`) states
    // its sides under that reading only, and a proof has no channel for it yet: refused alone,
    // as unstated, ahead of any other reason (ticket krust-hookless-dv-reading-claims).
    let unstated = parsed_attributes
        .frontend_readings
        .first()
        .copied()
        .map(UnstatedDefinedness::AxiomReading)
        .or(unstated);
    let origin = parsed_attributes
        .origins
        .into_iter()
        .next()
        .expect("a parsed sentence has exactly one origin");
    let frontend_readings = frontend_readings(&claim.attributes).map_err(DefinitionError::Claim)?;
    let attributes = ClaimAttributes {
        label: parsed_attributes.label,
        unique_id: parsed_attributes.unique_id,
        trusted: claim.attributes.has(KoreAttribute::Trusted),
        source: origin.source,
        location: origin.location,
        sentence,
    };
    Ok(lhs
        .into_iter()
        .map(|(lhs, requires_reads)| ReachabilityClaim {
            lhs,
            rhs: rhs.clone(),
            existentials: existentials.clone(),
            mode,
            attributes: attributes.clone(),
            unstated: unstated.clone(),
            open_literals: open_literals.clone(),
            requires_reads,
            ensures_reads,
            frontend_readings: frontend_readings.clone(),
        })
        .collect())
}

/// The left-hand disjuncts, each with the registry rows its `requires` reads
/// ([`ReachabilityClaim::requires_reads`]), and the right-hand disjuncts of a claim
/// `left => right` (`right` under its modality and existentials) with the rows their `ensures`
/// read ([`ReachabilityClaim::ensures_reads`]), their predicates read with `reading` outside
/// the frontend's condition slots.
#[allow(clippy::type_complexity)]
fn claim_sides(
    definition: &BackendDefinition,
    parameters: &[crate::term::Name],
    left: &kore::Pattern,
    right: &kore::Pattern,
    reading: PredicateReading,
) -> Result<(Vec<(Pattern, RequiresReads)>, (Vec<Pattern>, RequiresReads)), DefinitionError> {
    let sides = |side: &kore::Pattern, slot: ConditionSlot| {
        // The split into disjuncts keeps a root `\and` and its arity, so each keeps the slot.
        let slot = if matches!(side, kore::Pattern::And { arguments, .. } if arguments.len() == 2) {
            slot
        } else {
            ConditionSlot::None
        };
        term_disjuncts(side)
            .into_iter()
            .map(|branch| {
                let (term, constraints) = internalize_side(
                    definition,
                    &branch,
                    parameters,
                    UnlicensedInjectionSite::Refuse,
                    slot,
                    reading,
                )?;
                // The rows the slot's reading reads, as `internalize_side` reads the slot: with
                // `PredicateReading::Slot` under every reading but `Unchecked`, which reads none.
                let reads = if reading == PredicateReading::Unchecked {
                    RequiresReads::default()
                } else {
                    condition_slot_reads(&branch, slot)
                };
                Ok((Pattern { term, constraints }, reads))
            })
            .collect::<Result<Vec<_>, DefinitionError>>()
    };
    // The `ensures` slots of the right-hand disjuncts, one destination, read the union of their
    // rows ([`ReachabilityClaim::ensures_reads`]).
    let mut ensures_reads = RequiresReads::default();
    let rhs = sides(right, ConditionSlot::Last)?
        .into_iter()
        .map(|(side, reads)| {
            ensures_reads = ensures_reads.union(reads);
            side
        })
        .collect();
    let lhs = sides(left, ConditionSlot::First)?;
    Ok((lhs, (rhs, ensures_reads)))
}

/// A set variable the claim holds, as [`UnstatedDefinedness::SetVariable`]: one of its sides'
/// terms or constraints, or an existential (a quantifier binds an element variable).
///
/// A claim's variables are read as ranging over the elements of its instances, and a set
/// variable denotes any set of them, which the simplifier and the solver, reading each term as
/// denoting at most one element, do not decide faithfully
/// (`definition::Admitted::refuse_set_variables`). Such a claim is refused, and is no
/// assumption either.
fn set_variable(
    lhs: &[Pattern],
    rhs: &[Pattern],
    existentials: &BTreeSet<Variable>,
) -> Option<UnstatedDefinedness> {
    let set = |variable: &Variable| variable.kind == crate::term::VariableKind::Set;
    let mut found = existentials.iter().find(|variable| set(variable)).cloned();
    for side in lhs.iter().chain(rhs) {
        let mut check = |term: &crate::term::Term| {
            if found.is_none() && crate::definedness::holds_set_variable(term) {
                found = term.attributes().variables.iter().find(|v| set(v)).cloned();
            }
        };
        check(&side.term);
        for constraint in &side.constraints {
            constraint.visit_terms(&mut check);
        }
    }
    found.map(|variable| UnstatedDefinedness::SetVariable(variable.name.to_string()))
}

/// Why the predicate reading refused a claim's side, when `error` is such a refusal: an
/// `\equals` that would read a term as a predicate, a connective over terms conjoined to a term,
/// a term of another sort than Bool read as a predicate, or one of a `SortBool` with no hook and
/// no value `true`.
fn refused_reading(error: &DefinitionError) -> Option<UnstatedDefinedness> {
    match error {
        DefinitionError::UnstatedDefinedness(UnstatedDefinedness::TermReadAsPredicate) => {
            Some(UnstatedDefinedness::TermReadAsPredicate)
        }
        DefinitionError::RulePattern(
            error @ (RulePatternError::TermConnectiveInConjunction { .. }
            | RulePatternError::NonBoolTermAsPredicate { .. }
            | RulePatternError::UnhookedBoolTermWithoutTrue { .. }),
        ) => Some(UnstatedDefinedness::RefusedReading(Box::new(error.clone()))),
        _ => None,
    }
}

/// `claim` with the constraints of its left-hand side and of every right-hand disjunct in
/// definedness-explicit form, as a request's are (`definedness::request_definedness`).
///
/// A claim's constraints select the instances the claim speaks about, and their meaning is the
/// pattern's alone: an atom over a term implies that term's definedness in every context, and an
/// equality of two possibly undefined terms holds where both denote nothing. Each rewrite of the
/// helper is an equivalence, so the claim denotes the same configurations after it, and the
/// statement is a fixed point. It reads the definition's ceil equations and value claims, so it
/// runs once the definition is complete. A side with no such form (an impure application whose
/// definedness a conditional would decide) leaves the claim as
/// written, with the reason in `unstated`, so that the definition still loads and its other
/// claims and its execution are unaffected; so does a claim with a predicate that the backend's
/// reading refuses (`internalize_reachability_claim`: an `\equals` that would read a term as a
/// predicate, a connective over terms conjoined to a term, a term of another sort than Bool
/// read as a predicate), which keeps its reason.
///
/// The reading this gives a claim's KORE is the one `k_rust::backend::proving::CLAIM_READING`
/// names in saved-proof digests: a change to it changes what a saved proof certifies, and must
/// name a new reading there.
pub(crate) fn with_explicit_definedness(
    definition: &BackendDefinition,
    mut claim: ReachabilityClaim,
) -> ReachabilityClaim {
    if claim.unstated.is_some() {
        return claim;
    }
    let stated = |constraints: &[crate::rule::Predicate]| {
        crate::definedness::request_definedness(definition, constraints.to_vec())
            .map_err(UnstatedDefinedness::from)
    };
    let sides = std::iter::once(&claim.lhs)
        .chain(&claim.rhs)
        .map(|side| stated(&side.constraints))
        .collect::<Result<Vec<_>, _>>();
    match sides {
        Ok(sides) => {
            let mut sides = sides.into_iter();
            claim.lhs.constraints = sides.next().expect("the left-hand side is stated");
            for (side, constraints) in claim.rhs.iter_mut().zip(sides) {
                side.constraints = constraints;
            }
        }
        Err(refusal) => claim.unstated = Some(refusal),
    }
    claim
}

fn extract_existentials(mut pattern: &kore::Pattern) -> (&kore::Pattern, Vec<&kore::Variable>) {
    let mut variables = Vec::new();
    while let kore::Pattern::Exists { variable, body, .. } = pattern {
        variables.push(variable.as_ref());
        pattern = body;
    }
    (pattern, variables)
}

#[cfg(test)]
mod tests {
    use k_rust_kore::kore::parser::parse_definition;

    use super::*;

    fn definition(claims: &str) -> BackendDefinition {
        let source = format!(
            r#"[]
            module MAIN
                sort SortS{{}} [hasDomainValues{{}}()]
                symbol c{{}}(SortS{{}}) : SortS{{}}
                    [function{{}}(), total{{}}(), injective{{}}(), no-evaluators{{}}()]
                alias weakExistsFinally{{S}}(S) : S
                    where weakExistsFinally{{S}}(@X:S) := @X:S []
                alias weakAlwaysFinally{{S}}(S) : S
                    where weakAlwaysFinally{{S}}(@X:S) := @X:S []
                {claims}
            endmodule []"#
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// A claim's constraints are its author's statement about its instances. `\not(true = p(X))`
    /// of a partial `p` holds where `p(X)` is undefined, so the stored form states `p(X)`'s
    /// definedness beside the atom, under the negation, and is a fixed point of the statement.
    #[test]
    fn stores_a_claims_constraints_with_their_definedness_stated_where_they_stand() {
        let source = r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                sort SortT{} []
                sort SortBool{} [hasDomainValues{}()]
                symbol c{}(SortS{}) : SortT{} [constructor{}()]
                symbol p{}(SortS{}) : SortBool{} [function{}(), no-evaluators{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                claim{} \implies{SortT{}}(
                    \and{SortT{}}(
                        c{}(X:SortS{}),
                        \not{SortT{}}(\equals{SortBool{}, SortT{}}(
                            \dv{SortBool{}}("true"),
                            p{}(X:SortS{})
                        ))
                    ),
                    weakAlwaysFinally{SortT{}}(\and{SortT{}}(c{}(X:SortS{}), \top{SortT{}}()))
                ) [label{}("negated")]
            endmodule []"#;
        let syntax = parse_definition(source).expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let [claim] = definition.reachability_claims() else {
            panic!("one claim: {:?}", definition.reachability_claims());
        };
        assert_eq!(claim.unstated, None);
        let [stored] = claim.lhs.constraints.as_slice() else {
            panic!("one constraint: {:?}", claim.lhs.constraints);
        };
        let crate::rule::Predicate::Not(negated) = stored else {
            panic!("the negation stays the constraint: {stored:?}");
        };
        let rendered = format!("{negated:?}");
        assert!(
            rendered.contains("Defined") || rendered.contains("Ceil"),
            "the atom's definedness is stated under the negation: {negated:?}"
        );
        assert_eq!(
            crate::definedness::request_definedness(&definition, claim.lhs.constraints.clone())
                .expect("a stated form is stated again"),
            claim.lhs.constraints,
            "the stored form is a fixed point"
        );
    }

    /// GAP K40: a claim's variables range over the elements of its instances, and a set
    /// variable denotes any set of them, which the simplifier and the solver do not read
    /// faithfully; so a claim holding one free, in a side's term or a side's constraint, is
    /// refused alone, naming it, and the alias parameters `@X` of the modalities, bound by their
    /// definitions, refuse nothing. (A quantifier over a set variable does not parse.)
    #[test]
    fn refuses_a_claim_holding_a_set_variable() {
        let claim = |label: &str, left: &str, right: &str| {
            format!(
                r#"claim{{}} \implies{{SortS{{}}}}({left}, weakAlwaysFinally{{SortS{{}}}}({right})) [label{{}}("{label}")]"#
            )
        };
        let definition = definition(
            &[
                claim(
                    "element",
                    r"c{}(X:SortS{})",
                    r"\and{SortS{}}(c{}(X:SortS{}), \top{SortS{}}())",
                ),
                claim(
                    "term",
                    r"c{}(@X:SortS{})",
                    r"\and{SortS{}}(c{}(@X:SortS{}), \top{SortS{}}())",
                ),
                claim(
                    "constraint",
                    r"\and{SortS{}}(\equals{SortS{}, SortS{}}(X:SortS{}, @Y:SortS{}), c{}(X:SortS{}))",
                    r"\and{SortS{}}(c{}(X:SortS{}), \top{SortS{}}())",
                ),
            ]
            .join("\n"),
        );
        let unstated = |label: &str| {
            definition
                .reachability_claims()
                .iter()
                .find(|claim| claim.attributes.label.as_deref() == Some(label))
                .unwrap_or_else(|| panic!("{label} is loaded"))
                .unstated
                .clone()
        };
        assert_eq!(unstated("element"), None);
        for (label, variable) in [("term", "@X"), ("constraint", "@Y")] {
            assert_eq!(
                unstated(label),
                Some(UnstatedDefinedness::SetVariable(variable.to_owned())),
                "{label}"
            );
        }
    }

    #[test]
    fn internalizes_one_and_all_path_claims_but_not_equation_claims() {
        let definition = definition(
            r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(\top{SortS{}}(), c{}(X:SortS{})),
                weakExistsFinally{SortS{}}(
                    \exists{SortS{}}(
                        Y:SortS{},
                        \and{SortS{}}(c{}(Y:SortS{}), \top{SortS{}}())
                    )
                )
            ) [label{}("one"), one-path{}(), trusted{}()]
            claim{} \implies{SortS{}}(
                \and{SortS{}}(\top{SortS{}}(), c{}(X:SortS{})),
                weakAlwaysFinally{SortS{}}(
                    \and{SortS{}}(c{}(X:SortS{}), \top{SortS{}}())
                )
            ) [label{}("all"), all-path{}()]
            claim{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(c{}(X:SortS{}), c{}(X:SortS{}))
            ) [label{}("equation")]
            "#,
        );

        assert_eq!(definition.claims().len(), 3);
        assert_eq!(definition.reachability_claims().len(), 2);
        assert_eq!(
            definition.reachability_claims()[0].mode,
            ReachabilityMode::OnePath
        );
        assert_eq!(
            definition.reachability_claims()[1].mode,
            ReachabilityMode::AllPath
        );
        assert!(definition.reachability_claims()[0].attributes.trusted);
        assert_eq!(
            definition.reachability_claims()[0]
                .existentials
                .iter()
                .map(|variable| variable.name.as_ref())
                .collect::<Vec<_>>(),
            vec!["Y"]
        );
    }

    #[test]
    fn distributes_term_disjunctions_into_rhs_branches() {
        let definition = definition(
            r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(\top{SortS{}}(), c{}(X:SortS{})),
                weakExistsFinally{SortS{}}(
                    \or{SortS{}}(
                        c{}(X:SortS{}),
                        c{}(\dv{SortS{}}("other"))
                    )
                )
            ) []
            "#,
        );

        assert_eq!(definition.reachability_claims()[0].rhs.len(), 2);
    }

    #[test]
    fn distributes_disjunctions_nested_inside_term_contexts() {
        let definition = definition(
            r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(\top{SortS{}}(), c{}(X:SortS{})),
                weakExistsFinally{SortS{}}(
                    c{}(
                        \or{SortS{}}(
                            X:SortS{},
                            \dv{SortS{}}("other")
                        )
                    )
                )
            ) []
            "#,
        );

        let claim = &definition.reachability_claims()[0];
        assert_eq!(claim.rhs.len(), 2);
        assert_ne!(claim.rhs[0].term, claim.rhs[1].term);
    }

    #[test]
    fn retains_predicate_disjunction_as_one_constraint() {
        let definition = definition(
            r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(\top{SortS{}}(), c{}(X:SortS{})),
                weakExistsFinally{SortS{}}(
                    \and{SortS{}}(
                        c{}(X:SortS{}),
                        \or{SortS{}}(
                            \equals{SortS{}, SortS{}}(X:SortS{}, X:SortS{}),
                            \bottom{SortS{}}()
                        )
                    )
                )
            ) []
            "#,
        );

        let claim = &definition.reachability_claims()[0];
        assert_eq!(claim.rhs.len(), 1);
        assert!(matches!(
            claim.rhs[0].constraints.as_slice(),
            [crate::rule::Predicate::Or(_)]
        ));
    }
}
