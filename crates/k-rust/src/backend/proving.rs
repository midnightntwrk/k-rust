//! Claim selection, saved-proof bookkeeping, and proof orchestration.

use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    fs, io,
    path::{Path, PathBuf},
};

use k_rust_backend::evaluation::{EvaluationMode, with_evaluation};
pub use k_rust_backend::provided_hooks::ProvidedHooks;
use k_rust_backend::{
    claim::{ReachabilityClaim, ReachabilityMode},
    definition::BackendDefinition,
    open_point::{Choice, Parameter, ParameterReading},
    proof::{ProofError, ProofOptions, ProofResult, prove_claim_under},
    smt::SmtSolver,
};
use k_rust_hooks::{HookTable, Manifest};
use k_rust_kore::{
    kore::{
        ast::{Attributes, Definition, KoreString, Module, Pattern, Sentence, Sort, Symbol},
        parser::parse_definition,
        printer::Printer,
    },
    names::KoreAttribute,
};

use serde::Serialize;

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
///
/// Each claim of a `V2` file also carries the provided hooks its proof depends on
/// ([`PROVIDED_HOOKS_ATTRIBUTE`]). That changes what the file records beside each proof, not what
/// a proof certifies, and every file written before the attribute was carries a digest that no
/// run now computes ([`saved_proofs_digest`] names the hook providers), so its proofs are set
/// aside by the digest, with its warning, and the format keeps `V2`. A claim that carries no such
/// attribute is not reused either.
///
/// `V3` adds, to each claim, the decided readings of open parameters its proof rests on
/// ([`DECIDED_READINGS_ATTRIBUTE`]; a8 ruling 2026-11-28: a proof resting only on decided readings is
/// saved, listing them). The format moves to `V3` so that a k-rust that predates the attribute,
/// which would reuse such a proof without warning of its readings, refuses the file as a later
/// format instead; a `V2` file, like every earlier format, is refused with a message naming its
/// format and asking for the file to be removed, so its claims are proved again.
const SAVED_PROOFS_FORMAT: &str = "kRustSavedProofsV3";

/// The prefix every k-rust saved-proof format marker from V2 on shares.
const SAVED_PROOFS_FORMAT_PREFIX: &str = "kRustSavedProofsV";

/// The saved-proof format markers k-rust wrote before [`SAVED_PROOFS_FORMAT`].
const EARLIER_SAVED_PROOFS_FORMATS: &[&str] = &["kRustModalitySafeProofsV1", "kRustSavedProofsV2"];

/// The attribute of a V2 saved-proof module that holds the SHA-256 digest, in lowercase hex, of
/// what the proofs were made under: the compiled definition without its claims and the run's
/// assumptions ([`saved_proofs_digest`]). Proofs are reused only under the same digest.
pub const SAVED_PROOFS_DEFINITION: &str = "kRustSavedProofsDefinition";

/// The attribute of each claim of a saved-proof module that lists, as string arguments in order,
/// the provided hooks its proof depends on ([`dependence_through_circularities`]): their entry
/// names (`k_rust_backend::provided_hooks`). A claim proven with no provided hook's value carries
/// it with no argument. The proof is reused with that set, so a claim reported proven from a
/// saved proof states the same dependence as when it was proven.
pub const PROVIDED_HOOKS_ATTRIBUTE: &str = "kRustProvidedHooks";

/// The attribute of each claim of a saved-proof module that lists the decided readings its proof
/// took at KCore's parameters (`k_rust_backend::open_point`): string arguments in pairs, each
/// a parameter's registry name followed by the reading. A proof is saved only when every reading
/// it rests on is decided ([`decided_reading`]): a decided reading is the semantics' answer at
/// its point, and the file's digest keys the reading mode and the whole registry
/// ([`saved_proofs_digest`]), so a saved proof cannot outlive the decisions it rests on (a8
/// ruling 2026-11-28). The proof is reused with that list, so a claim reported proven from a
/// saved proof reports the same readings (`--report-readings`, [`super::readings`]), and a run
/// that applies it as a circularity rests on them too.
///
/// A claim without the attribute rests on none: under this digest a k-rust that wrote no such
/// attribute saved only proofs that took no reading. That covers the claim's own `requires` and
/// `ensures` (`k_rust_backend::claim::ReachabilityClaim::requires_reads` and `ensures_reads`):
/// one whose condition encoding reads `requires-predicate-at-bool` or
/// `requires-of-several-values-or` is proven in default mode only with that reading listed, and
/// a strict proof never proves it (it stops at the start for a `requires`, and leaves a leaf
/// that reaches the destination open for an `ensures`), so it is never saved without the
/// attribute. A claim whose attribute is not such a list,
/// or names a pair the registry's choice does not admit, supports nothing.
pub const DECIDED_READINGS_ATTRIBUTE: &str = "kRustDecidedReadings";

/// The readings of open parameters a proof rests on.
pub type ProofReadings = BTreeSet<ParameterReading>;

/// What a saved proof depends on beyond the definition and the assumptions its digest keys: the
/// provided hooks ([`PROVIDED_HOOKS_ATTRIBUTE`]) and the readings of open parameters
/// ([`DECIDED_READINGS_ATTRIBUTE`]) its proof and the circularities it may apply rest on.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ProofDependence {
    pub hooks: ProvidedHooks,
    pub readings: ProofReadings,
}

/// `reading` of the registry parameter named `parameter` when the parameter's choice admits it
/// (its default, or one of its policy's picks): a decided reading, the semantics' answer at the
/// point. `None` for an unknown parameter, an undecided one, and a reading its choice does not
/// take, such as a load reading that only withholds.
pub fn decided_reading(parameter: &str, reading: &str) -> Option<ParameterReading> {
    let parameter = Parameter::listed(parameter)?;
    let reading = match &parameter.choice {
        Choice::Default(default) => (*default == reading).then_some(*default)?,
        Choice::Policy { picks, .. } => picks.iter().find(|pick| **pick == reading).copied()?,
        Choice::Undecided => return None,
    };
    Some(ParameterReading {
        parameter: parameter.name,
        reading,
    })
}

/// Whether `reading` is decided ([`decided_reading`], k-rust-backend's
/// [`ParameterReading::is_decided`]), so that a proof resting on it may be saved.
pub fn is_decided(reading: ParameterReading) -> bool {
    reading.is_decided()
}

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
/// - `equation-requires-readings-recorded-7`: an equation's `requires` read at its condition slot
///   records `requires-predicate-at-bool` and `requires-of-several-values-or` where the step rests
///   on them, so a strict proof that applies such an equation now stops at the row, and a
///   default-mode proof lists the reading. The previous reading took both silently, so a saved
///   strict `proven` could stand where a fresh proof stops, and a saved default-mode proof lists
///   no reading where a fresh one lists it; a cache must give what a fresh run gives in every
///   mode, so every proof saved under the previous reading is set aside (ruling a8). Unreleased,
///   so extended rather than renamed: both condition slots of a claim written as that encoding
///   record the same rows. Its `requires`
///   (`k_rust_backend::claim::ReachabilityClaim::requires_reads`) is read at the proof's start,
///   a strict proof stopping there; its `ensures` (`ensures_reads`) wherever a leaf's outcome rests on the destination (one that reaches it, and, for an
///   encoding under a negation, a stuck one that does not), a strict proof leaving that leaf
///   open; and a circularity or trusted lemma whose `requires` or `ensures` reads one applies
///   only in default mode, which lists the reading.
/// - `equation-requires-readings-recorded-8`: a claim records the frontend claim readings it was
///   written under, `claim-all-path` of `claim-without-path-attribute` for a claim with no path
///   attribute and `counter-any` of `claim-unmentioned-counter` for one leaving the generated
///   counter to the path (`k_rust_backend::claim::ReachabilityClaim::frontend_readings`): a
///   default-mode proof lists them and a strict one stops at the claim's start unless the run
///   grants them. A proof saved before lacks them, so it would list no reading where a fresh
///   proof lists them, and serve `proven` to a strict run where a fresh proof stops; a cache
///   must give what a fresh run gives, so every proof saved under the previous reading is set
///   aside.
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
const CLAIM_READING: &str = "equation-requires-readings-recorded-8";

/// The provider of a definition's hook table that computes some of its provided hooks
/// (`k_rust_backend::hook_table`), by its identity: what a proof that evaluated one of its hooks
/// is relative to.
///
/// A hook module is named by the SHA-256 of its bytes, which fixes every value it computes. A
/// provider built into k-rust (`k-rust-hooks-krypto` in the default table) has no bytes of its
/// own and is named by its name: its code is k-rust's, so a change to what it computes is a
/// change of k-rust, which names a new `CLAIM_READING` where it can turn a `proven` answer into
/// another, as any other correction does.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
pub struct ProviderIdentity {
    /// The provider's name, as its manifest declares it.
    pub provider: String,
    /// The identity of the hook module it was loaded from, 64 lowercase hexadecimal digits;
    /// `None` for a provider built into k-rust.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub module: Option<String>,
}

impl ProviderIdentity {
    /// The identity of the provider whose manifest is `manifest`: the hook module `module_of`
    /// names for one of the namespaces it serves, else built in. A module serves the namespaces
    /// its manifest declares and no other provider of the table serves them, so a namespace
    /// tells the module that serves it apart even from another module with the same provider
    /// name.
    fn of(manifest: &Manifest, module_of: &dyn Fn(&str) -> Option<String>) -> Self {
        Self {
            provider: manifest.provider.clone(),
            module: manifest
                .namespaces
                .iter()
                .find_map(|namespace| module_of(namespace)),
        }
    }
}

impl std::fmt::Display for ProviderIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.module {
            Some(module) => write!(formatter, "{} (hook module {module})", self.provider),
            None => write!(formatter, "{} (built in)", self.provider),
        }
    }
}

/// One provided hook of a definition: an entry of its hook table, by the entry's name (the name
/// a proof's record uses, `k_rust_backend::provided_hooks`, for an application of the entry's
/// alias too), and the provider that computes it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ProvidedHook {
    /// The entry's name (`KRYPTO.keccak256`).
    pub hook: String,
    /// Its provider.
    #[serde(flatten)]
    pub provider: ProviderIdentity,
}

/// Every provided hook of `table`, sorted by name, each with its provider's identity
/// (`ProviderIdentity::of`); `module_of` gives the identity of the hook module that serves a
/// namespace, `None` for a namespace no module serves.
pub fn provided_hooks(
    table: &HookTable,
    module_of: &dyn Fn(&str) -> Option<String>,
) -> Vec<ProvidedHook> {
    let mut hooks = table
        .providers()
        .flat_map(|provider| {
            let manifest = provider.manifest();
            let identity = ProviderIdentity::of(manifest, module_of);
            manifest.entries.iter().map(move |entry| ProvidedHook {
                hook: entry.name.clone(),
                provider: identity.clone(),
            })
        })
        .collect::<Vec<_>>();
    hooks.sort_by(|left, right| left.hook.cmp(&right.hook));
    hooks
}

/// The identity of every provider of `table` (`ProviderIdentity::of`), sorted.
pub fn provider_identities(
    table: &HookTable,
    module_of: &dyn Fn(&str) -> Option<String>,
) -> Vec<ProviderIdentity> {
    let mut identities = table
        .providers()
        .map(|provider| ProviderIdentity::of(provider.manifest(), module_of))
        .collect::<Vec<_>>();
    identities.sort_unstable();
    identities.dedup();
    identities
}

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
    /// The identity of every provider of the run's hook table ([`provider_identities`]): the
    /// default table's and those of the hook modules `kprove --hook-module` adds. A proof that
    /// evaluated a provided hook certifies its claim for the function that hook's provider
    /// computes, so it holds for that provider only.
    pub providers: &'a [ProviderIdentity],
    /// The reading mode the run's proofs read K's open parameters in
    /// (`k_rust_backend::open_point`): a saved proof is served only to a run of the same mode
    /// and the same registry choices (`open_point::registry_text`), which the digest names.
    pub reading_mode: k_rust_backend::open_point::ReadingMode,
    /// The named readings the run's proofs run under (`kprove --reading`,
    /// `k_rust_backend::open_point::NamedReadings::readings`): a proof made under them certifies
    /// its claim under them, so a saved one is served only to a run that grants the same ones.
    /// None adds nothing to the digest, so a run without grants keeps its digest.
    pub named_readings: &'a [k_rust_backend::open_point::ParameterReading],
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
/// found, not what a found one certifies, and are not bound. The providers of the run's hook
/// table are hashed by identity in sorted order, since the names they serve are disjoint and
/// their order changes no evaluation; every run hashes them, a run whose table has none
/// included, so a saved proof is reused only under the providers it was made with. The
/// providers are named as a whole rather than those a proof evaluated, which the file records
/// claim by claim ([`PROVIDED_HOOKS_ATTRIBUTE`]): a provider whose hooks a proof did not
/// evaluate does not change what it certifies, but the digest binds the whole file at once.
///
/// A digest written before the providers were named (by a k-rust that saved no claim's
/// [`PROVIDED_HOOKS_ATTRIBUTE`]) never equals one written now, so such a file's proofs are not
/// reused: none of them says which provided hooks it evaluated, and reusing one would report its
/// claim as independent of every provider whether or not it is.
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
        // The reading mode and the registry's choices the proofs were made under: a k-rust that
        // names a claim reading names these too.
        part(b"reading-mode");
        match assumptions.reading_mode {
            k_rust_backend::open_point::ReadingMode::Default => part(b"default"),
            k_rust_backend::open_point::ReadingMode::Strict => part(b"strict"),
        }
        part(b"open-point-registry");
        part(k_rust_backend::open_point::registry_text().as_bytes());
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
    let mut providers = assumptions.providers.to_vec();
    providers.sort_unstable();
    providers.dedup();
    part(b"providers");
    part(&(providers.len() as u64).to_le_bytes());
    for provider in &providers {
        match &provider.module {
            Some(module) => {
                part(b"module");
                part(module.as_bytes());
            }
            None => part(b"built-in"),
        }
        part(provider.provider.as_bytes());
    }
    if !assumptions.named_readings.is_empty() {
        part(b"named-readings");
        part(&(assumptions.named_readings.len() as u64).to_le_bytes());
        for named in assumptions.named_readings {
            part(named.parameter.as_bytes());
            part(named.reading.as_bytes());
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
                 under other assumptions (trusted claims, SMT prelude, --allow-vacuous, hook \
                 providers) or by a k-rust that read claims otherwise (digest {}, this run's \
                 {definition}); its proofs are not reused, and the file is rewritten with this \
                 run's",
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
    /// whose id is in `reusable` ([`reusable_proof_ids`]), each with the provided hooks and the
    /// readings the saved proofs that support it depend on ([`PROVIDED_HOOKS_ATTRIBUTE`],
    /// [`DECIDED_READINGS_ATTRIBUTE`]; their union, when several do). A saved claim without the
    /// hooks attribute supports none: what its proof depends on is unknown, and no set may stand
    /// for it; nor does one whose readings attribute is malformed or names a reading that is not
    /// decided.
    pub fn proven_ids(
        &self,
        spec_module: &Module,
        reusable: &BTreeSet<String>,
    ) -> BTreeMap<ProvenClaim, ProofDependence> {
        spec_module
            .sentences
            .iter()
            .filter_map(|sentence| {
                let id = claim_proof_key(sentence)?;
                if !reusable.contains(&id.id) {
                    return None;
                }
                let mut supported = false;
                let mut dependence = ProofDependence::default();
                for saved in &self.claims {
                    if !saved_claim_supports(saved, sentence) {
                        continue;
                    }
                    if let (Some(saved_hooks), Some(saved_readings)) = (
                        saved_claim_provided_hooks(saved),
                        saved_claim_readings(saved),
                    ) {
                        supported = true;
                        dependence.hooks.extend(saved_hooks);
                        dependence.readings.extend(saved_readings);
                    }
                }
                supported.then_some((id, dependence))
            })
            .collect()
    }

    /// Write the claims of `spec_module` whose identity is in `proven_ids`, each with the
    /// provided hooks and readings it maps to ([`PROVIDED_HOOKS_ATTRIBUTE`],
    /// [`DECIDED_READINGS_ATTRIBUTE`]), under the definition digest `definition`.
    pub fn save(
        &self,
        spec_module: &Module,
        proven_ids: &BTreeMap<ProvenClaim, ProofDependence>,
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
    proven_ids: &BTreeMap<ProvenClaim, ProofDependence>,
    definition: &str,
) -> Definition {
    let declarations = spec_module
        .sentences
        .iter()
        .filter(|sentence| !matches!(sentence, Sentence::Axiom { .. } | Sentence::Claim { .. }))
        .cloned();
    let claims = spec_module.sentences.iter().filter_map(|sentence| {
        let dependence = proven_ids.get(&claim_proof_key(sentence)?)?;
        let mut sentence = sentence.clone();
        if let Sentence::Claim { attributes, .. } = &mut sentence {
            attributes.0.retain(|attribute| {
                !matches!(attribute, Pattern::Application { symbol, .. }
                    if symbol.name == PROVIDED_HOOKS_ATTRIBUTE
                        || symbol.name == DECIDED_READINGS_ATTRIBUTE)
            });
            attributes
                .0
                .push(provided_hooks_attribute(&dependence.hooks));
            attributes.0.push(readings_attribute(&dependence.readings));
        }
        Some(sentence)
    });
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

/// The [`PROVIDED_HOOKS_ATTRIBUTE`] of a saved claim whose proof depends on `hooks`.
fn provided_hooks_attribute(hooks: &ProvidedHooks) -> Pattern {
    Pattern::Application {
        symbol: Symbol {
            name: PROVIDED_HOOKS_ATTRIBUTE.into(),
            sort_parameters: Vec::new(),
        },
        arguments: hooks
            .iter()
            .map(|hook| Pattern::String(KoreString::from_bytes(hook.as_bytes())))
            .collect(),
    }
}

/// The provided hooks a saved claim's [`PROVIDED_HOOKS_ATTRIBUTE`] lists; `None` when it has no
/// such attribute, or one that is not a list of strings, so its dependence is unknown.
#[doc(hidden)]
pub fn saved_claim_provided_hooks(sentence: &Sentence) -> Option<ProvidedHooks> {
    let Sentence::Claim { attributes, .. } = sentence else {
        return None;
    };
    let arguments = attributes.0.iter().find_map(|attribute| match attribute {
        Pattern::Application { symbol, arguments } if symbol.name == PROVIDED_HOOKS_ATTRIBUTE => {
            Some(arguments)
        }
        _ => None,
    })?;
    arguments
        .iter()
        .map(|argument| match argument {
            Pattern::String(hook) => hook.as_utf8().ok().map(str::to_owned),
            _ => None,
        })
        .collect()
}

/// The [`DECIDED_READINGS_ATTRIBUTE`] of a saved claim whose proof rests on `readings`.
fn readings_attribute(readings: &ProofReadings) -> Pattern {
    Pattern::Application {
        symbol: Symbol {
            name: DECIDED_READINGS_ATTRIBUTE.into(),
            sort_parameters: Vec::new(),
        },
        arguments: readings
            .iter()
            .flat_map(|reading| [reading.parameter, reading.reading])
            .map(|text| Pattern::String(KoreString::from_bytes(text.as_bytes())))
            .collect(),
    }
}

/// The readings a saved claim's [`DECIDED_READINGS_ATTRIBUTE`] lists: none when it has no such
/// attribute (see the attribute's documentation); `None` when the attribute is not a list of
/// parameter and reading string pairs, or names a pair that is not decided
/// ([`decided_reading`]), so what its proof rests on is unknown here.
#[doc(hidden)]
pub fn saved_claim_readings(sentence: &Sentence) -> Option<ProofReadings> {
    let Sentence::Claim { attributes, .. } = sentence else {
        return None;
    };
    let Some(arguments) = attributes.0.iter().find_map(|attribute| match attribute {
        Pattern::Application { symbol, arguments } if symbol.name == DECIDED_READINGS_ATTRIBUTE => {
            Some(arguments)
        }
        _ => None,
    }) else {
        return Some(ProofReadings::new());
    };
    fn text(argument: &Pattern) -> Option<&str> {
        match argument {
            Pattern::String(text) => text.as_utf8().ok(),
            _ => None,
        }
    }
    let (pairs, remainder) = arguments.as_chunks::<2>();
    if !remainder.is_empty() {
        return None;
    }
    pairs
        .iter()
        .map(|[parameter, reading]| decided_reading(text(parameter)?, text(reading)?))
        .collect()
}

/// How a claim of a proof run was settled, for [`dependence_through_circularities`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClaimSettlement {
    /// The run proved it, or tried to, with every claim of the run available as a circularity;
    /// with the provided hooks its own proof evaluated (`ProofResult::provided_hooks`).
    Proved(ProvidedHooks),
    /// A saved proof proves it ([`SavedProofs::proven_ids`]), which depends on these hooks.
    Saved(ProvidedHooks),
    /// No proof: the claim is trusted (an assumption, which reads no hook) or refused.
    Unproved,
}

/// The provided hooks each claim of a run depends on, given how each was settled: those its own
/// proof evaluated, and those of every claim it may apply as a circularity, transitively.
///
/// Every claim of a `kprove` run is a circularity of every proof of it (`prove_claim`'s
/// `circularities`), so a claim the run proved may apply each claim of the run, and each claim
/// that one may apply in turn. The relation "may apply" is the same for every proof the run
/// makes, so its transitive closure is the relation itself, and the fixed point of the union
/// along it is reached in one step: a proved claim depends on the union `U` of what every proved
/// claim evaluated and every saved proof depends on. A saved proof was made in an earlier run,
/// which recorded its whole dependence then, its own circularities included, and applies none
/// of this run's claims, so it keeps its set; an unproved claim depends on nothing, and an
/// assumption another proof applies adds nothing to it.
///
/// It is a bound, not what each proof applied. A proof's leaves record the claims applied on
/// their paths, and the dependence could be read from them only if every application a verdict
/// rests on reached a reported leaf, which nothing here establishes (a branch the proof found
/// empty after applying a claim, for one). The bound over-reports a proof that applied no claim
/// at all, which is sound: a proof stated relative to more providers than it read holds for each
/// of them.
pub fn dependence_through_circularities(claims: &[ClaimSettlement]) -> Vec<ProvidedHooks> {
    let mut union = ProvidedHooks::new();
    for claim in claims {
        match claim {
            ClaimSettlement::Proved(hooks) | ClaimSettlement::Saved(hooks) => {
                union.extend(hooks.iter().cloned());
            }
            ClaimSettlement::Unproved => {}
        }
    }
    claims
        .iter()
        .map(|claim| match claim {
            ClaimSettlement::Proved(_) => union.clone(),
            ClaimSettlement::Saved(hooks) => hooks.clone(),
            ClaimSettlement::Unproved => ProvidedHooks::new(),
        })
        .collect()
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

/// Run the backend proof algorithm under the named readings `named` (`kprove --reading`,
/// `k_rust_backend::proof::prove_claim_under`); selection and presentation remain caller
/// contracts.
pub fn run_claim(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    circularities: &[&ReachabilityClaim],
    options: ProofOptions,
    named: &k_rust_backend::open_point::NamedReadings,
    solver: &dyn SmtSolver,
) -> Result<ProofResult, ProofError> {
    // A proof route: it evaluates only consequences of the definition, whatever scope the
    // caller runs it in (`k_rust_backend::evaluation`).
    with_evaluation(EvaluationMode::Proof, || {
        prove_claim_under(definition, claim, circularities, options, named, solver)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hooks(names: &[&str]) -> ProvidedHooks {
        names.iter().map(|name| (*name).to_owned()).collect()
    }

    /// Every claim the run proves may apply every claim of the run, so each depends on what any
    /// of them evaluated and on what the saved proofs it may apply depend on, whatever order the
    /// claims were proven in: the first claim depends on what the last evaluated. A saved proof
    /// keeps its recorded set, and a trusted or refused claim depends on nothing and adds nothing.
    #[test]
    fn a_claim_depends_on_every_claim_it_may_apply_as_a_circularity() {
        let settlements = [
            ClaimSettlement::Proved(ProvidedHooks::new()),
            ClaimSettlement::Unproved,
            ClaimSettlement::Saved(hooks(&["KRYPTO.sha256"])),
            ClaimSettlement::Proved(hooks(&["KRYPTO.keccak256"])),
        ];
        let all = hooks(&["KRYPTO.keccak256", "KRYPTO.sha256"]);
        assert_eq!(
            dependence_through_circularities(&settlements),
            [
                all.clone(),
                ProvidedHooks::new(),
                hooks(&["KRYPTO.sha256"]),
                all,
            ]
        );
        // Claims that evaluate none, with no saved proof among them, depend on none.
        assert_eq!(
            dependence_through_circularities(&[
                ClaimSettlement::Proved(ProvidedHooks::new()),
                ClaimSettlement::Unproved,
            ]),
            [ProvidedHooks::new(), ProvidedHooks::new()]
        );
    }

    fn digest_with(definition: &Definition, providers: &[ProviderIdentity]) -> String {
        saved_proofs_digest(
            definition,
            "SPEC",
            &ProofAssumptions {
                trusted: &BTreeSet::new(),
                smt_prelude: None,
                allow_vacuous: false,
                providers,
                reading_mode: k_rust_backend::open_point::ReadingMode::Default,
                named_readings: &[],
            },
        )
    }

    /// The saved-proof digest names every provider of the run's table by its identity: a
    /// built-in provider by its name, a hook module by its SHA-256. Another module, another
    /// built-in provider, or one provider fewer gives another digest; the order the providers
    /// are given in does not.
    #[test]
    fn the_saved_proof_digest_names_each_provider_s_identity() {
        let definition = parse_definition(
            r#"[]
            module SPEC
              sort SortS{} []
            endmodule []"#,
        )
        .unwrap();
        let krypto = ProviderIdentity {
            provider: "k-rust-hooks-krypto".into(),
            module: None,
        };
        let module = |digest: char| ProviderIdentity {
            provider: "toy".into(),
            module: Some(std::iter::repeat_n(digest, 64).collect()),
        };
        let with_module = digest_with(&definition, &[krypto.clone(), module('a')]);
        assert_eq!(
            with_module,
            digest_with(&definition, &[module('a'), krypto.clone()])
        );
        assert_ne!(
            with_module,
            digest_with(&definition, &[krypto.clone(), module('b')])
        );
        let built_in = digest_with(&definition, std::slice::from_ref(&krypto));
        assert_ne!(with_module, built_in);
        assert_ne!(built_in, digest_with(&definition, &[]));
        assert_ne!(
            built_in,
            digest_with(
                &definition,
                &[ProviderIdentity {
                    provider: "another-krypto".into(),
                    module: None,
                }]
            )
        );
    }

    /// A saved claim is reused with the provided hooks it was saved with, and a saved claim that
    /// carries none (written before they were saved) is not reused: its dependence is unknown.
    #[test]
    fn a_saved_claim_is_reused_with_its_provided_hooks_and_only_with_them() {
        let definition = parse_definition(
            r#"[]
            module SPEC
              sort SortS{} []
              claim{} \implies{SortS{}}(\top{SortS{}}(), weakAlwaysFinally{SortS{}}(\top{SortS{}}())) [UNIQUE'Unds'ID{}("first")]
            endmodule []"#,
        )
        .unwrap();
        let spec = &definition.modules[0];
        let first = ProvenClaim {
            id: "first".into(),
            mode: ReachabilityMode::AllPath,
        };
        let reusable = BTreeSet::from(["first".to_owned()]);
        let keccak = ProofDependence {
            hooks: hooks(&["KRYPTO.keccak256"]),
            readings: ProofReadings::new(),
        };
        let file = saved_proof_definition(
            spec,
            &BTreeMap::from([(first.clone(), keccak.clone())]),
            "digest",
        );
        let saved = SavedProofs {
            path: None,
            claims: file.modules[0]
                .sentences
                .iter()
                .filter(|sentence| matches!(sentence, Sentence::Claim { .. }))
                .cloned()
                .collect(),
        };
        assert_eq!(
            saved.proven_ids(spec, &reusable),
            BTreeMap::from([(first, keccak)])
        );
        let unrecorded = SavedProofs {
            path: None,
            claims: spec
                .sentences
                .iter()
                .filter(|sentence| matches!(sentence, Sentence::Claim { .. }))
                .cloned()
                .collect(),
        };
        assert!(unrecorded.proven_ids(spec, &reusable).is_empty());
    }

    /// At a row decided `rest`, the value krust picks for itself in default mode (owner ruling,
    /// relayed by a8 2026-11-28) is no registry decision: it is not decided, so a proof resting
    /// on it is not saved and a run that takes it warns of it. The row's own `rest` is decided.
    ///
    /// Moved: rfind-below-zero, search-at-length, count-empty-needle, kk:t712's former row
    /// and replace-empty-needle gave `rest` with krust's pick; the value krust computed there is
    /// now each row's default, decided and no pick, and find-negative-index is no row (cause:
    /// KCore's rel51). Moved: replaceat-empty-off-range gave `rest` with krust's picks `letter`
    /// and `unspecified`; it is decided `description`, and `letter` is no decision (cause:
    /// KCore's rel44a). Moved: string-count-overlapping-occurrences gave `rest` with krust's pick
    /// `left-to-right`, now the row's default, decided and no pick (cause: KCore's rel64).
    /// Moved: kk:t712's row is gone, its readings t802's, and krust's no value at `chrChar` of
    /// a surrogate's number is string-surrogate-code-points' default `scalar-values-only`,
    /// decided and no pick (cause: CHRROWS).
    #[test]
    fn krust_picks_at_rest_rows_are_not_decided() {
        // krust's answer at a `total` symbol, the value the declaration gives, none named.
        // Moved: krust's own pick `sign-kept` at float-nan-sign-after-negation (`--Float` of a
        // NaN as the format's NaN literal's element) was one; nothing takes it now. Moved:
        // rangemap-choice-which-key's `least-first` was one, and is no pick since a8's ruling of
        // 2026-12-04 (T716REST): an entry reading the row's `rest` does not admit, which a
        // default-mode run no longer takes; it is undecided all the same.
        let (parameter, pick) = ("float-to-int-non-finite", "unspecified");
        let row = Parameter::named(parameter).expect("a registry row");
        assert!(row.krust_pick(pick), "{parameter} {pick}");
        assert!(!is_decided(ParameterReading {
            parameter: row.name,
            reading: pick,
        }));
        assert!(is_decided(ParameterReading {
            parameter: row.name,
            reading: "rest",
        }));
        let least = Parameter::named("rangemap-choice-which-key").expect("a registry row");
        assert!(!least.krust_pick("least-first"));
        assert!(!is_decided(ParameterReading {
            parameter: least.name,
            reading: "least-first",
        }));
        for (parameter, default) in [
            ("rfind-below-zero", "bound-at-or-before"),
            ("search-at-length", "occurs-at-length"),
            ("count-empty-needle", "description"),
            ("string-surrogate-code-points", "scalar-values-only"),
            ("replace-empty-needle", "description"),
            ("string-count-overlapping-occurrences", "left-to-right"),
        ] {
            let row = Parameter::named(parameter).expect("a registry row");
            assert!(!row.krust_pick(default), "{parameter} {default}");
            assert!(
                is_decided(ParameterReading {
                    parameter: row.name,
                    reading: default,
                }),
                "{parameter} {default}"
            );
        }
        // replaceat-empty-off-range, decided `description` since rel44a: its default is decided,
        // and krust's former pick there, `letter`, is no decision.
        assert!(is_decided(ParameterReading {
            parameter: "replaceat-empty-off-range",
            reading: "description",
        }));
        assert!(!is_decided(ParameterReading {
            parameter: "replaceat-empty-off-range",
            reading: "letter",
        }));
    }

    /// A saved claim lists the readings its proof rests on (`kRustDecidedReadings`), and a later
    /// run reads them back with it. Only decided readings are read back: a listed pair the
    /// registry's choice does not admit (here the weakest reading of `total{}()` alone, which
    /// only withholds) leaves the claim unsupported. A claim without the attribute rests on none.
    #[test]
    fn a_saved_claim_is_reused_with_the_decided_readings_it_lists() {
        let residue = decided_reading("mint-literal-out-of-range", "residue")
            .expect("residue is the parameter's default");
        assert!(is_decided(residue));
        let withholding = ParameterReading {
            parameter: "total-attribute-meaning",
            reading: "states-nothing",
        };
        assert!(!is_decided(withholding));
        assert_eq!(
            decided_reading("mint-literal-out-of-range", "no-value"),
            None
        );
        assert_eq!(decided_reading("no-such-parameter", "residue"), None);

        let definition = parse_definition(
            r#"[]
            module SPEC
              sort SortS{} []
              claim{} \implies{SortS{}}(\top{SortS{}}(), weakAlwaysFinally{SortS{}}(\top{SortS{}}())) [UNIQUE'Unds'ID{}("first")]
            endmodule []"#,
        )
        .unwrap();
        let spec = &definition.modules[0];
        let first = ProvenClaim {
            id: "first".into(),
            mode: ReachabilityMode::AllPath,
        };
        let reusable = BTreeSet::from(["first".to_owned()]);
        let reloaded = |readings: ProofReadings| {
            let file = saved_proof_definition(
                spec,
                &BTreeMap::from([(
                    first.clone(),
                    ProofDependence {
                        hooks: ProvidedHooks::new(),
                        readings,
                    },
                )]),
                "digest",
            );
            let claims = file.modules[0]
                .sentences
                .iter()
                .filter(|sentence| matches!(sentence, Sentence::Claim { .. }))
                .cloned()
                .collect::<Vec<_>>();
            SavedProofs { path: None, claims }.proven_ids(spec, &reusable)
        };
        let decided = ProofReadings::from([residue]);
        assert_eq!(
            reloaded(decided.clone()),
            BTreeMap::from([(
                first.clone(),
                ProofDependence {
                    hooks: ProvidedHooks::new(),
                    readings: decided,
                }
            )])
        );
        assert!(reloaded(ProofReadings::from([residue, withholding])).is_empty());
        // The spec's own claim carries neither attribute: no hooks attribute, so unsupported;
        // with an empty hooks attribute and no readings attribute, it rests on no reading.
        let mut bare = spec.sentences[1].clone();
        if let Sentence::Claim { attributes, .. } = &mut bare {
            attributes
                .0
                .push(provided_hooks_attribute(&ProvidedHooks::new()));
        }
        assert_eq!(saved_claim_readings(&bare), Some(ProofReadings::new()));
    }
}
