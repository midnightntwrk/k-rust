//! Claim selection, saved-proof bookkeeping, and proof orchestration.

use std::{
    collections::BTreeSet,
    error::Error,
    fs, io,
    path::{Path, PathBuf},
};

use k_rust_backend::evaluation::{EvaluationMode, with_evaluation};
use k_rust_backend::{
    claim::{ReachabilityClaim, ReachabilityMode},
    definition::BackendDefinition,
    proof::{ProofError, ProofOptions, ProofResult, prove_claim},
    smt::SmtSolver,
};
use k_rust_kore::{
    kore::{
        ast::{Attributes, Definition, KoreString, Module, Pattern, Sentence, Sort, Symbol},
        parser::parse_definition,
        printer::Printer,
    },
    names::KoreAttribute,
};

use super::BackendError;

#[doc(hidden)]
pub const SAVED_PROOFS_MODULE: &str =
    "haskell-backend-saved-claims-43943e50-f723-47cd-99fd-07104d664c6d";
/// The version of the saved-proof format, which a saved-proof file carries as an attribute of its
/// module and must carry to be read.
///
/// `kRustModalitySafeProofsV1` keyed a proof by its claim's unique id and modality, but recorded a
/// claim with a left-hand disjunction, one claim per disjunct under one id, as soon as its first
/// disjunct was proven, recorded a claim under an id that also named another claim, and recorded
/// proofs that assumed unproven claims as circularities, so a V1 file may record a claim that is
/// not proven and is rejected. `V2` records a claim only once every disjunct is proven, never
/// under an id two different claims carry, only from a run whose every claim is proven, saved or
/// trusted, and together with the digest of the definition the proofs were made under
/// ([`SAVED_PROOFS_DEFINITION`]). A later change of what a saved proof certifies defines `V3`
/// and rejects `V2` files the same way.
const SAVED_PROOFS_FORMAT: &str = "kRustSavedProofsV2";

/// The prefix every k-rust saved-proof format marker from V2 on shares.
const SAVED_PROOFS_FORMAT_PREFIX: &str = "kRustSavedProofsV";

/// The saved-proof format markers k-rust wrote before [`SAVED_PROOFS_FORMAT`].
const EARLIER_SAVED_PROOFS_FORMATS: &[&str] = &["kRustModalitySafeProofsV1"];

/// The attribute of a V2 saved-proof module that holds the SHA-256 digest, in lowercase hex, of
/// what the proofs were made under: the compiled definition without its claims and the run's
/// assumptions ([`saved_proofs_digest`]). Proofs are reused only under the same digest.
pub const SAVED_PROOFS_DEFINITION: &str = "kRustSavedProofsDefinition";

/// The unique id `k-rust-backend` gives a claim with neither a unique id nor a label, which every
/// such claim shares: it names no claim.
const UNKNOWN_UNIQUE_ID: &str = "UNKNOWN";

/// The digest saved proofs are bound to: the SHA-256 of the compiled definition's sentences
/// other than claims, as the compact printer prints each, module by module.
///
/// It covers every declaration and axiom of every module, the specification module's lemmas
/// included, with their attributes, and the module attributes, so a change to the semantics or
/// to a lemma gives another digest. A sentence's attributes name its source file and position,
/// so moving a file, or a sentence within it, gives another digest too. It leaves out the
/// claims, which the file records claim by claim; the order of modules and of sentences within
/// a module, which compilation does not fix; the specification module's name and attributes,
/// and the definition's attributes. So a claim proven under one specification module is reused
/// under another whose sentences come from the same files at the same positions.
pub fn definition_digest(definition: &Definition, spec_module: &str) -> String {
    use sha2::{Digest, Sha256};
    let printer = Printer::compact();
    let mut modules = definition
        .modules
        .iter()
        .map(|module| {
            let (name, attributes) = if module.name == spec_module {
                ("SPECIFICATION".to_owned(), String::new())
            } else {
                (
                    module.name.clone(),
                    module
                        .attributes
                        .0
                        .iter()
                        .map(|attribute| printer.print_pattern(attribute))
                        .collect::<Vec<_>>()
                        .join(","),
                )
            };
            let mut sentences = module
                .sentences
                .iter()
                .filter(|sentence| !matches!(sentence, Sentence::Claim { .. }))
                .map(|sentence| printer.print_sentence(sentence))
                .collect::<Vec<_>>();
            sentences.sort_unstable();
            (name, attributes, sentences)
        })
        .collect::<Vec<_>>();
    modules.sort_unstable();
    let mut hasher = Sha256::new();
    for (name, attributes, sentences) in modules {
        for part in std::iter::once(name)
            .chain(std::iter::once(attributes))
            .chain(sentences)
        {
            hasher.update((part.len() as u64).to_le_bytes());
            hasher.update(part.as_bytes());
        }
    }
    hasher
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

/// The meaning k-rust gives a claim's KORE, which [`saved_proofs_digest`] names. A proof
/// certifies its claim under that meaning, and a later k-rust may give the same KORE another, so
/// proofs saved under another reading are not reused. Readings, latest last:
/// - none named: a claim's own constraints were decided as written, with a partial operation
///   read as total;
/// - `claim-constraints-with-definedness-1`: a claim's own constraints, on both sides, are read
///   with their matching-logic meaning, definedness included (`ReachabilityClaim`), and a claim
///   whose constraints have no such form is refused;
/// - `claim-predicates-as-written-2`: as the previous, with every predicate read as written
///   outside the frontend's condition slots, so a claim with an `\equals` whose operand is a
///   connective over terms or a predicate beside a term, a connective over terms conjoined to a
///   term, or a term of another sort than Bool read as a predicate is refused; the previous
///   reading gave some of them a meaning they do not have, and proved some. A refused claim is
///   refused before any saved proof is looked up, but a proof saved under the previous reading
///   may prove another claim that used a now-refused claim as a circularity, and would be
///   reused as proven on a false assumption; no saved proof records the circularities it used,
///   so every proof saved under the previous reading is set aside;
/// - `definition-condition-equalities-with-definedness-3`: definition conditions use the same
///   faithful reading of partial equalities before simplification or SMT, including equality
///   of two empty terms. Previously the negation of such an equality could enable a rule
///   incorrectly and prove a false claim; proofs of unchanged claims are therefore invalidated;
/// - `solver-atoms-with-operand-definedness-4`: the solver reads every atom with its operands'
///   domains, so an atom over a partial term holds only where the term is defined, whatever form
///   the simplifier left the predicates in; and a conditional ceil equation's instance is a
///   solver fact only where the terms it binds are defined; and an `smt-lemma` is a solver fact
///   only where its `requires` holds with its operands' domains, or is left out when no closed
///   formula states them. Under the previous reading an atom the simplifier had left without a
///   `\ceil` of its partial operand was decided through the operation's total SMT value, a ceil
///   equation's instance at an undefined term forced that term's domain, and a lemma was
///   asserted where its `requires`' total reading held and K's did not, so the solver could
///   answer valid or unsatisfiable where K does not, and so
///   discharge a step or prune a branch, and prove a false claim, with neither the claim nor the
///   definition changed; every proof saved under the previous reading is set aside;
/// - `solver-set-variable-conjunctions-refused-5`: the solver refuses a term-level `\and` both of
///   whose sides hold set variables, at every sort, so no atom over it is posed. Such a
///   conjunction may denote several elements (`@S ∧ @T` with `S = T = {-1, 0}`), and the previous
///   reading took it as one opaque SMT constant, so facts K satisfies (an atom over it defined
///   and neither `true` nor `false`) were contradictory to the solver, which could answer valid
///   or unsatisfiable where K does not, and so prove a false claim; every proof saved under the
///   previous reading is set aside. Unreleased, so extended rather than renamed (GAP K40): a
///   claim holding a set variable free, on either side or as an existential, is refused
///   (`UnstatedDefinedness::SetVariable`), and the solver refuses every term that may denote
///   several elements, a set variable outside a conjunction with a side that holds none
///   included. A set variable denotes any set of elements, while the simplifier's rewrites
///   (`true = notBool c` read as `\not(c = true)`) and the solver's one-value reading hold only
///   for terms denoting at most one, so a claim's predicates over one could be decided where K
///   does not entail the decision;
/// - `discarded-operand-conjunction-definedness-6`: the definedness of an operand `#if`,
///   `andThenBool` or `orElseBool` discards states the `\ceil` of each term-level `\and` in it.
///   A conjunction is defined only where its sides share an element, which their own
///   definedness does not imply, and every application is strict, so
///   `#if true #then X #else (X /\ 0) #fi` is `X` only where `X` is 0. The previous reading
///   stated only the sides' definedness, so `\not(X = #if true #then X #else (X /\ 0) #fi)`
///   was `\bottom` where K satisfies it at every `X` but 0, and a claim whose constraints held
///   such an operand could be proven vacuously, or a branch pruned; every proof saved under the
///   previous reading is set aside.
///
/// The backend gives a claim its reading when it internalizes it
/// (`k_rust_backend::claim::internalize_reachability_claim` and
/// `k_rust_backend::claim::with_explicit_definedness`); a change there that changes what a
/// claim's KORE means must name a new reading here. More generally, any correction that can
/// turn a `proven` answer for an unchanged claim, definition and assumptions into another answer
/// must name a new reading: a correction to the reading of definition conditions, to the
/// solver's reading of a predicate, or to the facts the solver is given. A change that only
/// proves more (a completeness gain) need not, since every answer the previous reading gave
/// still holds.
const CLAIM_READING: &str = "discarded-operand-conjunction-definedness-6";

/// The assumptions of a proof run that change what a `proven` claim certifies, beside the
/// compiled definition ([`saved_proofs_digest`]).
pub struct ProofAssumptions<'a> {
    /// The unique ids of the claims the run trusts, after `--trusted`: each is an assumption of
    /// every proof of the run.
    pub trusted: &'a BTreeSet<String>,
    /// The text of the SMT prelude, whose assertions the solver takes as axioms.
    pub smt_prelude: Option<&'a str>,
    /// Whether the run accepts branches that reach no configuration.
    pub allow_vacuous: bool,
    /// The identities (64 hexadecimal digits each) of the hook modules the run's table serves
    /// beside the default table (`kprove --hook-module`): a proof certifies its claim for the
    /// functions those modules compute, so it holds for those modules only.
    pub hook_modules: &'a [String],
}

/// The digest a run's saved proofs are bound to: the `CLAIM_READING`, the
/// [`definition_digest`] and the run's [`ProofAssumptions`].
///
/// A proof certifies its claim only under the assumptions it was made under, so a saved proof is
/// reused only by a run that makes the same ones. A trusted claim counts as the claim sentence
/// that states it, as the compact printer prints it; the trusted sentences are hashed in sorted
/// order, so the order of the claims and of the `--trusted` options does not matter. A trusted
/// claim with neither a unique id nor a label is named by no id (`UNKNOWN_UNIQUE_ID`), so every
/// claim sentence without one then counts as trusted, which can only make the digest differ more
/// often. The run's bounds (depth, breadth, timeouts, search order, counterexample count,
/// simplification iterations, minimum depth) decide only whether a proof is
/// found, not what a found one certifies, and are not bound. The hook modules are hashed by
/// identity in sorted order, since the names they serve are disjoint and their order changes no
/// evaluation; a run with none adds nothing, so its digest is the one a k-rust without hook
/// modules wrote.
pub fn saved_proofs_digest(
    definition: &Definition,
    spec_module: &str,
    assumptions: &ProofAssumptions<'_>,
) -> String {
    saved_proofs_digest_under_reading(definition, spec_module, assumptions, Some(CLAIM_READING))
}

/// [`saved_proofs_digest`] under the claim reading `reading`; `None` is the digest a k-rust that
/// named no reading wrote. For tests of files saved by an earlier k-rust.
#[doc(hidden)]
pub fn saved_proofs_digest_under_reading(
    definition: &Definition,
    spec_module: &str,
    assumptions: &ProofAssumptions<'_>,
    reading: Option<&str>,
) -> String {
    use sha2::{Digest, Sha256};
    let printer = Printer::compact();
    let unknown_trusted = assumptions.trusted.contains(UNKNOWN_UNIQUE_ID);
    let mut trusted = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter(|sentence| match claim_unique_id(sentence) {
            Some(id) => assumptions.trusted.contains(&id),
            None => unknown_trusted && matches!(sentence, Sentence::Claim { .. }),
        })
        .map(|sentence| printer.print_sentence(sentence))
        .collect::<Vec<_>>();
    trusted.sort_unstable();
    trusted.dedup();
    let mut hasher = Sha256::new();
    let mut part = |bytes: &[u8]| {
        hasher.update((bytes.len() as u64).to_le_bytes());
        hasher.update(bytes);
    };
    if let Some(reading) = reading {
        part(b"claim-reading");
        part(reading.as_bytes());
    }
    part(b"definition");
    part(definition_digest(definition, spec_module).as_bytes());
    part(b"trusted");
    part(&(trusted.len() as u64).to_le_bytes());
    for sentence in &trusted {
        part(sentence.as_bytes());
    }
    match assumptions.smt_prelude {
        Some(prelude) => {
            part(b"smt-prelude");
            part(prelude.as_bytes());
        }
        None => part(b"no-smt-prelude"),
    }
    part(if assumptions.allow_vacuous {
        b"allow-vacuous"
    } else {
        b"reject-vacuous"
    });
    if !assumptions.hook_modules.is_empty() {
        let mut modules = assumptions.hook_modules.to_vec();
        modules.sort_unstable();
        modules.dedup();
        part(b"hook-modules");
        part(&(modules.len() as u64).to_le_bytes());
        for module in &modules {
            part(module.as_bytes());
        }
    }
    hasher
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn saved_proofs_format_attribute() -> Pattern {
    Pattern::Application {
        symbol: Symbol {
            name: SAVED_PROOFS_FORMAT.into(),
            sort_parameters: Vec::new(),
        },
        arguments: Vec::new(),
    }
}

/// A proof identity is the emitted claim ID together with its reachability modality.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ProvenClaim {
    pub id: String,
    pub mode: ReachabilityMode,
}

impl ProvenClaim {
    pub fn from_claim(claim: &ReachabilityClaim) -> Self {
        Self {
            id: claim.attributes.unique_id.clone(),
            mode: claim.mode,
        }
    }

    pub fn supports(&self, claim: &Self) -> bool {
        self.id == claim.id
            && (self.mode == ReachabilityMode::AllPath || claim.mode == ReachabilityMode::OnePath)
    }
}

/// K's proof-module filter, with the CLI's exact-or-unique-suffix label resolution.
#[derive(Debug, Default)]
pub struct ClaimFilter {
    pub selected: Vec<String>,
    pub excluded: Vec<String>,
    pub trusted: Vec<String>,
}

pub fn filter_claims(
    claims: &[ReachabilityClaim],
    filter: &ClaimFilter,
) -> Result<Vec<ReachabilityClaim>, Box<dyn Error>> {
    let labels = claims
        .iter()
        .filter_map(|claim| claim.attributes.label.clone())
        .collect::<Vec<_>>();
    let selected = resolve_claim_labels(&labels, &filter.selected)?;
    let excluded = resolve_claim_labels(&labels, &filter.excluded)?;
    let trusted = resolve_claim_labels(&labels, &filter.trusted)?;
    if let Some(label) = selected.intersection(&excluded).next() {
        return Err(format!("label `{label}` used for both --claim and --exclude").into());
    }

    Ok(claims
        .iter()
        .filter_map(|claim| {
            let Some(label) = &claim.attributes.label else {
                return Some(claim.clone());
            };
            if excluded.contains(label) || (!selected.is_empty() && !selected.contains(label)) {
                return None;
            }
            let mut claim = claim.clone();
            if trusted.contains(label) {
                claim.attributes.trusted = true;
            }
            Some(claim)
        })
        .collect())
}

pub fn resolve_claim_labels(
    labels: &[String],
    requested: &[String],
) -> Result<BTreeSet<String>, Box<dyn Error>> {
    let mut selected = BTreeSet::new();
    // Invariant: selected contains the exact resolved label for every preceding request.
    for requested in requested {
        if labels.iter().any(|label| label == requested) {
            selected.insert(requested.clone());
            continue;
        }
        let suffix = format!(".{requested}");
        // The disjuncts of one claim share its label, so a label counts once: only distinct
        // claims make a request ambiguous.
        let matches = labels
            .iter()
            .filter(|label| label.ends_with(&suffix))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        match matches.as_slice() {
            [] => {
                return Err(format!("no modal reachability claim has label `{requested}`").into());
            }
            [label] => {
                selected.insert((**label).clone());
            }
            _ => {
                return Err(format!(
                    "claim label `{requested}` is ambiguous; matches {}",
                    matches
                        .iter()
                        .map(|label| format!("`{label}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
                .into());
            }
        }
    }
    Ok(selected)
}

/// The optional saved-proof ledger and its fixed wire-format module.
pub struct SavedProofs {
    path: Option<PathBuf>,
    claims: Vec<Sentence>,
}

impl SavedProofs {
    /// The saved proofs at `path`, for the run whose [`saved_proofs_digest`] is `definition`.
    ///
    /// A missing file holds none. A file not in format `SAVED_PROOFS_FORMAT` is an error, which
    /// names the format it is in, so nothing is overwritten that a user did not remove. A file
    /// made under another definition holds proofs of that definition, which certify nothing here:
    /// they are ignored, with a warning, and the file is rewritten for this definition.
    pub fn load(path: Option<&Path>, definition: &str) -> Result<Self, Box<dyn Error>> {
        let Some(path) = path else {
            return Ok(Self {
                path: None,
                claims: Vec::new(),
            });
        };
        if !path.exists() {
            return Ok(Self {
                path: Some(path.to_owned()),
                claims: Vec::new(),
            });
        }
        let file = parse_definition(&fs::read_to_string(path)?)?;
        let module = file
            .modules
            .iter()
            .find(|module| module.name == SAVED_PROOFS_MODULE)
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "saved proof file `{}` has no `{SAVED_PROOFS_MODULE}` module",
                        path.display()
                    ),
                )
            })?;
        let markers = module
            .attributes
            .0
            .iter()
            .filter_map(|attribute| match attribute {
                Pattern::Application { symbol, arguments } if arguments.is_empty() => {
                    Some(symbol.name.as_str())
                }
                _ => None,
            })
            .filter(|name| {
                name.starts_with(SAVED_PROOFS_FORMAT_PREFIX)
                    || EARLIER_SAVED_PROOFS_FORMATS.contains(name)
            })
            .collect::<Vec<_>>();
        if !markers.contains(&SAVED_PROOFS_FORMAT) {
            let found = match markers.first() {
                Some(marker) if EARLIER_SAVED_PROOFS_FORMATS.contains(marker) => {
                    format!("is in the earlier saved-proof format {marker}")
                }
                Some(marker) => format!(
                    "is in saved-proof format {marker}, which this kprove does not read (a later \
                     k-rust may have written it)"
                ),
                None => "carries no saved-proof format marker (it predates \
                         modality-aware proof identities, or is not a k-rust file)"
                    .to_owned(),
            };
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "saved proof file `{}` {found}; this kprove reads and writes \
                     {SAVED_PROOFS_FORMAT}; remove the file and rerun kprove",
                    path.display()
                ),
            )
            .into());
        }
        let digest = module
            .attributes
            .0
            .iter()
            .find_map(|attribute| match attribute {
                Pattern::Application { symbol, arguments }
                    if symbol.name == SAVED_PROOFS_DEFINITION =>
                {
                    match arguments.as_slice() {
                        [Pattern::String(digest)] => digest.as_utf8().ok(),
                        _ => None,
                    }
                }
                _ => None,
            });
        if digest != Some(definition) {
            eprintln!(
                "warning: saved proof file `{}` was written for another compiled definition, \
                 under other assumptions (trusted claims, SMT prelude, --allow-vacuous) or by a \
                 k-rust that read claims otherwise (digest {}, this run's {definition}); its \
                 proofs are not reused, and the file is rewritten with this run's",
                path.display(),
                digest.unwrap_or("missing"),
            );
            return Ok(Self {
                path: Some(path.to_owned()),
                claims: Vec::new(),
            });
        }
        Ok(Self {
            path: Some(path.to_owned()),
            claims: module
                .sentences
                .iter()
                .filter(|sentence| matches!(sentence, Sentence::Claim { .. }))
                .cloned()
                .collect(),
        })
    }

    /// The proof identities of the claims of `spec_module` a saved proof supports, among those
    /// whose id is in `reusable` ([`reusable_proof_ids`]).
    pub fn proven_ids(
        &self,
        spec_module: &Module,
        reusable: &BTreeSet<String>,
    ) -> BTreeSet<ProvenClaim> {
        spec_module
            .sentences
            .iter()
            .filter_map(|sentence| {
                let id = claim_proof_key(sentence)?;
                (reusable.contains(&id.id)
                    && self
                        .claims
                        .iter()
                        .any(|saved| saved_claim_supports(saved, sentence)))
                .then_some(id)
            })
            .collect()
    }

    /// Write the claims of `spec_module` whose identity is in `proven_ids`, under the definition
    /// digest `definition`.
    pub fn save(
        &self,
        spec_module: &Module,
        proven_ids: &BTreeSet<ProvenClaim>,
        definition: &str,
    ) -> Result<(), Box<dyn Error>> {
        let Some(path) = &self.path else {
            return Ok(());
        };
        let file = saved_proof_definition(spec_module, proven_ids, definition);
        fs::write(path, Printer::pretty(100).print_definition(&file))?;
        Ok(())
    }
}

#[doc(hidden)]
pub fn saved_proof_definition(
    spec_module: &Module,
    proven_ids: &BTreeSet<ProvenClaim>,
    definition: &str,
) -> Definition {
    let declarations = spec_module
        .sentences
        .iter()
        .filter(|sentence| !matches!(sentence, Sentence::Axiom { .. } | Sentence::Claim { .. }))
        .cloned();
    let claims = spec_module
        .sentences
        .iter()
        .filter(|sentence| claim_proof_key(sentence).is_some_and(|id| proven_ids.contains(&id)))
        .cloned();
    Definition {
        attributes: Attributes::default(),
        modules: vec![Module {
            name: SAVED_PROOFS_MODULE.into(),
            sentences: declarations.chain(claims).collect(),
            attributes: Attributes(vec![
                saved_proofs_format_attribute(),
                Pattern::Application {
                    symbol: Symbol {
                        name: SAVED_PROOFS_DEFINITION.into(),
                        sort_parameters: Vec::new(),
                    },
                    arguments: vec![Pattern::String(KoreString::from_bytes(
                        definition.as_bytes(),
                    ))],
                },
            ]),
        }],
    }
}

#[doc(hidden)]
pub fn claim_unique_id(sentence: &Sentence) -> Option<String> {
    let Sentence::Claim { attributes, .. } = sentence else {
        return None;
    };
    attributes
        .string(KoreAttribute::UniqueId)
        .ok()
        .flatten()
        .or_else(|| attributes.string(KoreAttribute::Label).ok().flatten())
        .map(str::to_owned)
}

fn claim_proof_key(sentence: &Sentence) -> Option<ProvenClaim> {
    let (_, _, mode, _, _, _) = claim_body(sentence)?;
    Some(ProvenClaim {
        id: claim_unique_id(sentence)?,
        mode,
    })
}

type ClaimBody<'a> = (
    &'a [String],
    &'a Sort,
    ReachabilityMode,
    &'a [Sort],
    &'a Pattern,
    &'a Pattern,
);

fn claim_body(sentence: &Sentence) -> Option<ClaimBody<'_>> {
    let Sentence::Claim {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return None;
    };
    let Pattern::Implies { sort, left, right } = pattern.as_ref() else {
        return None;
    };
    let Pattern::Application { symbol, arguments } = right.as_ref() else {
        return None;
    };
    let mode = match symbol.name.as_str() {
        "weakExistsFinally" => ReachabilityMode::OnePath,
        "weakAlwaysFinally" => ReachabilityMode::AllPath,
        _ => return None,
    };
    let [right] = arguments.as_slice() else {
        return None;
    };
    Some((parameters, sort, mode, &symbol.sort_parameters, left, right))
}

fn saved_claim_supports(saved: &Sentence, target: &Sentence) -> bool {
    let (
        Some((saved_parameters, saved_sort, saved_mode, saved_mode_sorts, saved_left, saved_right)),
        Some((
            target_parameters,
            target_sort,
            target_mode,
            target_mode_sorts,
            target_left,
            target_right,
        )),
    ) = (claim_body(saved), claim_body(target))
    else {
        return false;
    };
    saved_parameters == target_parameters
        && saved_sort == target_sort
        && saved_mode_sorts == target_mode_sorts
        && saved_left == target_left
        && saved_right == target_right
        && (saved_mode == ReachabilityMode::AllPath || target_mode == ReachabilityMode::OnePath)
}

/// Whether `left` and `right` are disjuncts of one claim sentence: a sentence with a left-hand
/// disjunction is internalized as one claim per disjunct, each with the sentence's attributes
/// (label, unique id, origin) and modality. The unique id alone does not tell sentences apart: two
/// claims with one body, one all-path and one one-path, share it.
fn same_sentence(left: &ReachabilityClaim, right: &ReachabilityClaim) -> bool {
    left.attributes.sentence == right.attributes.sentence
}

/// The unique ids a proof may be recorded, reused and saved under: those that name one claim
/// body. An id is the claim's `UNIQUE'Unds'ID`, else its label, else `UNKNOWN`; K source gives
/// each claim text its own, but a claim written in KORE may carry none (`UNKNOWN`, shared by
/// every such claim) or another claim's label. An id whose claim sentences do not all have one
/// body (the same disjuncts, each with the same left-hand side, right-hand sides and
/// existentials; the modality may differ, as `ProvenClaim::supports` reads it) names no claim,
/// and neither does `UNKNOWN`.
pub fn reusable_proof_ids(claims: &[ReachabilityClaim]) -> BTreeSet<String> {
    type Body<'a> = Vec<(
        &'a k_rust_backend::rewrite::Pattern,
        &'a [k_rust_backend::rewrite::Pattern],
        &'a BTreeSet<k_rust_backend::term::Variable>,
    )>;
    let mut sentences = std::collections::BTreeMap::<usize, (&str, Body<'_>)>::new();
    for claim in claims {
        sentences
            .entry(claim.attributes.sentence)
            .or_insert_with(|| (claim.attributes.unique_id.as_str(), Vec::new()))
            .1
            .push((&claim.lhs, claim.rhs.as_slice(), &claim.existentials));
    }
    let mut bodies = std::collections::BTreeMap::<&str, Vec<&Body<'_>>>::new();
    for (id, body) in sentences.values() {
        bodies.entry(id).or_default().push(body);
    }
    bodies
        .into_iter()
        .filter(|(id, bodies)| {
            *id != UNKNOWN_UNIQUE_ID && bodies.windows(2).all(|pair| pair[0] == pair[1])
        })
        .map(|(id, _)| id.to_owned())
        .collect()
}

/// The position of each claim among the disjuncts of its claim sentence, as (1-based index,
/// count): the disjuncts of a sentence are internalized in order and consecutively.
pub fn disjunct_positions(claims: &[ReachabilityClaim]) -> Vec<(usize, usize)> {
    let mut positions = Vec::with_capacity(claims.len());
    let mut start = 0;
    while start < claims.len() {
        let count = claims[start..]
            .iter()
            .take_while(|claim| same_sentence(claim, &claims[start]))
            .count();
        positions.extend((1..=count).map(|index| (index, count)));
        start += count;
    }
    positions
}

pub(super) fn select_claim<'a>(
    definition: &'a BackendDefinition,
    selector: Option<&str>,
) -> Result<(usize, &'a ReachabilityClaim), BackendError> {
    if let Some(selector) = selector {
        if let Some(index) = selector
            .strip_prefix('#')
            .and_then(|value| value.parse().ok())
        {
            return definition
                .reachability_claims()
                .get(index)
                .map(|claim| (index, claim))
                .ok_or_else(|| {
                    BackendError::new(format!("no reachability claim at index {index}"))
                });
        }
        // A claim with a left-hand disjunction is one claim per disjunct under one label and
        // unique id, and it holds only if every disjunct does; a request proves one claim, so a
        // name that selects several disjuncts is refused with their `#index` selectors.
        let named = select_claims(definition, selector)?;
        return match named.as_slice() {
            [claim] => Ok(*claim),
            disjuncts => Err(BackendError::new(format!(
                "claim {selector:?} has {} left-hand disjuncts, which a proof request proves one \
                 at a time; select each by its index: {}",
                disjuncts.len(),
                disjuncts
                    .iter()
                    .map(|(index, _)| format!("#{index}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ))),
        };
    }
    match definition.reachability_claims() {
        [claim] => Ok((0, claim)),
        [] => Err(BackendError::new(
            "the selected module contains no reachability claims",
        )),
        claims if claims.iter().all(|claim| same_sentence(claim, &claims[0])) => {
            Err(BackendError::new(format!(
                "the selected module's one claim has {} left-hand disjuncts, which a proof \
                 request proves one at a time; select each by its index: {}",
                claims.len(),
                (0..claims.len())
                    .map(|index| format!("#{index}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )))
        }
        claims => Err(BackendError::new(format!(
            "the selected module contains {} reachability claims; select one by label or #index",
            claims.len()
        ))),
    }
}

/// Every claim `selector` names: the claim at `#index`, or each disjunct of the first claim
/// sentence with that label or unique id.
pub(super) fn select_claims<'a>(
    definition: &'a BackendDefinition,
    selector: &str,
) -> Result<Vec<(usize, &'a ReachabilityClaim)>, BackendError> {
    if let Some(index) = selector
        .strip_prefix('#')
        .and_then(|value| value.parse().ok())
    {
        return definition
            .reachability_claims()
            .get(index)
            .map(|claim| vec![(index, claim)])
            .ok_or_else(|| BackendError::new(format!("no reachability claim at index {index}")));
    }
    let claims = definition.reachability_claims();
    let Some(first) = claims.iter().find(|claim| {
        claim.attributes.label.as_deref() == Some(selector)
            || claim.attributes.unique_id == selector
    }) else {
        return Err(BackendError::new(format!(
            "no reachability claim named {selector:?}"
        )));
    };
    Ok(claims
        .iter()
        .enumerate()
        .filter(|(_, claim)| same_sentence(claim, first))
        .collect())
}

/// Run the backend proof algorithm; selection and presentation remain caller contracts.
pub fn run_claim(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    circularities: &[&ReachabilityClaim],
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> Result<ProofResult, ProofError> {
    // A proof route: it evaluates only consequences of the definition, whatever scope the
    // caller runs it in (`k_rust_backend::evaluation`).
    with_evaluation(EvaluationMode::Proof, || {
        prove_claim(definition, claim, circularities, options, solver)
    })
}
