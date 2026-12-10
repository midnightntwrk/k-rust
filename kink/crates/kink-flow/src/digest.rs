//! The digests that key kink-flow's caches.
//!
//! The execution digest ([`execution_digest`]: the loaded definition without positions) and the
//! program digest key the result cache (flow README 5.3), tier 1 and the pattern cache. The
//! specification digest ([`spec_digest`]: every source byte) keys the resolution and census
//! memos, whose values cite lines, texts and sources, and names the specification in every
//! document. F-14 adds the other keys of the outcome cache (README 7.5): the tier-1 context and the
//! position-free mutation identity. The code identity every cache key holds is the
//! evaluation identity (`crate::evaluation`, `evaluation`; 2026-11-30, in place of
//! kink-campaign's `identity::kink_build`, which the run document still names).
//!
//! Every digest is `payload_digest(domain, canonical JSON)` (kink-patch), so it depends on
//! values, never on how `FLOW.toml` or `MUTATIONS.toml` is formatted, and a program's id enters
//! none: renaming a program keeps its cached result and outcomes.
//!
//! **Hook modules** (hook-modules HM-41a). A hook module computes the values of the hooks its
//! namespace serves, so a run of a definition that hooks into it is a function of the module's
//! bytes as much as of the definition's: the same KORE text names only the namespace
//! (`hook{}("NS.name")`), and runs with whichever module serves it. So each module of
//! `[spec] hook_modules` ([`crate::manifest::HookModule`]) is a member of both the specification
//! payload and the execution payload ([`hook_modules_member`]): every store keyed on either
//! digest, the result cache, tier 1's outcome context, the mutant ends, the pattern cache, the
//! definition traces and the resolution and census memos, misses when a module's bytes change.
//! The member names each module by its identity only, sorted, so the order the modules are
//! written in and the paths they are read from are no input of a key (the identity is the
//! content; a namespace is a function of it); and it is absent without modules, so a
//! specification without modules keeps both digests exactly: the member changes no key that
//! names no module (each store's key also names `evaluation`, so a store survives a rebuild of
//! kink only where its key says so, which this member does not change).

use crate::{
    admit::{AdmittedSpec, CaseInputs},
    manifest::{Budget, FlowManifest, Program},
    observed::ResultProjection,
    results::budget_value,
};
use k_rust::definition::{Attributes, Definition, FlatModule};
use kink_corpus::SourceFile;
use kink_native::{K_RUST_REVISION, execution::SolverProfile};
use kink_patch::{
    Baseline, Edit, POSITION_KEYS, Patch, SentenceFingerprint, Sha256Digest, canonical_json,
    payload_digest, sha256,
};
use serde_json::{Value, json};

/// Domain of the specification digest.
pub const SPEC_DOMAIN: &str = "kink-flow/spec/v1";
/// Domain of the program digest.
pub const PROGRAM_DOMAIN: &str = "kink-flow/program/v1";

/// The payload of the specification digest: the k-rust revision and solver profile of this
/// build, how the specification is loaded, every non-builtin source file the load read
/// (`files`, kink-corpus `load_source`), as `{name, sha256}` sorted by name, and the
/// `assume_joined` premises when there are any, the cells the result record keeps
/// (`FlowManifest::record_cells`, sorted) when the projections narrow them, and the hook modules
/// ([`hook_modules_member`]) when there are any. Builtin sources are fixed by the k-rust revision.
pub fn spec_payload(manifest: &FlowManifest, files: &[SourceFile]) -> Value {
    let spec = &manifest.spec;
    let mut files = files
        .iter()
        .map(|file| (file.name.clone(), file.sha256.to_string()))
        .collect::<Vec<_>>();
    files.sort();
    let mut payload = json!({
        "k_rust_revision": K_RUST_REVISION,
        "profile": SolverProfile::BUILD.name(),
        "entry": spec.entry,
        "main_module": spec.main_module,
        "syntax_module": spec.syntax_module,
        "md_selector": spec.md_selector,
        "include_dirs": spec.include_dirs,
        "files": files
            .into_iter()
            .map(|(name, sha256)| json!({"name": name, "sha256": sha256}))
            .collect::<Vec<_>>(),
    });
    // The author's premises (fz26 KINK-BASELINE-FINDINGS): every verdict is relative to them, so
    // every store keyed on this digest misses when they change. Absent when there are none, so a
    // specification without premises keeps its digest.
    if !spec.assume_joined.is_empty() {
        payload["assume_joined"] = json!(spec.assume_joined);
    }
    // The compared cells, when the manifest narrows them: a program's comparable result holds
    // the ends its second slot projects, so every store keyed on this digest misses when they
    // change. Absent when nothing is narrowed (no `[[projection]]`, or one that keeps every
    // cell), so such a manifest keeps its digest, and a manifest that narrows by projections has
    // the member `[result] cells` gave the same cells; which cells the specification declares
    // unobservable is in its files.
    if let Some(mut cells) = manifest.record_cell_names() {
        cells.sort();
        cells.dedup();
        payload["result_cells"] = json!(cells);
    }
    if let Some(modules) = hook_modules_member(manifest) {
        payload["hook_modules"] = modules;
    }
    payload
}

/// The `hook_modules` member of the specification and execution payloads (module docs, "Hook
/// modules"): `[{sha256}]`, one per module of `[spec] hook_modules`, its identity, sorted; `None`
/// when the manifest names no module, so the payloads then have the members they had before
/// modules existed. A module named twice under two paths stays twice (a loader refuses the
/// second, whose namespace the first already serves).
pub fn hook_modules_member(manifest: &FlowManifest) -> Option<Value> {
    if manifest.hook_modules.is_empty() {
        return None;
    }
    let mut identities = manifest
        .hook_modules
        .iter()
        .map(|module| module.sha256.to_string())
        .collect::<Vec<_>>();
    identities.sort();
    Some(
        identities
            .into_iter()
            .map(|sha256| json!({"sha256": sha256}))
            .collect(),
    )
}

/// The specification digest of README 5.3.
pub fn spec_digest(manifest: &FlowManifest, files: &[SourceFile]) -> Sha256Digest {
    payload_digest(
        SPEC_DOMAIN,
        canonical_json(&spec_payload(manifest, files)).as_bytes(),
    )
}

/// The payload of a program digest: the sha256 of the program's bytes (its file's bytes, or
/// its inline text) when it has a program, its start sort, its configuration variables'
/// texts sorted by name, and, when it has typed inputs, each one's decoded term.
///
/// A case document at the K level binds its program text (`PGM`) and its variables' texts by
/// name (`CaseInputs::texts`), and they enter here as the program text and `variables` of a
/// `[[program]]` do: one stated each way with the same texts and start sort has one payload, and
/// so shares every record, since the run reads only the configuration assembled from those texts.
///
/// The program enters by its bytes whichever way the front end binds them
/// ([`crate::admit::InputDecoder::program`]: `$PGM` text, another variable's text, or a term),
/// so a program bound as `$PGM` text has the digest it had before front ends could bind
/// programs. A program bound as `$PGM` text enters by that text's bytes, which are the file's
/// bytes under kink's rule and under a front end that binds them unchanged; a front end that
/// rewrites the text it binds to `$PGM` keys the program by what it binds. How the bytes bind is
/// a function of the definition and of the build that read them, which the result and outcome
/// keys name beside the program digest.
///
/// A typed input enters by what it denotes, not by how it is written: `{name, kast_sha256}`,
/// the variable's K name and the sha256 of the KAST JSON of its decoded term (k-rust
/// `kast::json::to_string`, which writes a term's content without its annotations, so two equal
/// terms give one text), sorted by name. Editing a value in a data or binary file an input reads
/// changes the term and so the digest, and reformatting the file does not. A program with a
/// program text and no typed inputs has exactly the payload it had before typed inputs existed,
/// so its digest, and every result and outcome cached under it, is unchanged.
///
/// A declared default the program takes ([`CaseInputs::defaults`]) enters by its value too:
/// `{name, kore_sha256}`, the variable's K name and the sha256 of the default's KORE text,
/// sorted by name, under `defaults`, absent when the program takes none. The default is part of
/// the definition, yet the execution digest does not see it: it is the loaded K definition's,
/// and a K configuration declares no defaults, so the K text is the same whatever the default.
/// So a program's digest, and every result and outcome cached under it, changes when only a
/// default it takes changes, and a program that binds every input keeps the payload it had
/// before defaults existed.
pub fn program_payload(program: &Program, inputs: &CaseInputs) -> Value {
    let mut variables = crate::admit::text_variables(program, inputs)
        .cloned()
        .collect::<Vec<_>>();
    variables.sort();
    let mut payload = json!({
        "start_sort": program.start_sort,
        "variables": variables
            .into_iter()
            .map(|(name, text)| json!({"name": name, "text": text}))
            .collect::<Vec<_>>(),
    });
    if let Some(text) = &inputs.text {
        payload["program_sha256"] = json!(sha256(text.as_bytes()).to_string());
    } else if let Some(bound) = &inputs.bound {
        payload["program_sha256"] = json!(bound.sha256.to_string());
    }
    if !inputs.typed.is_empty() {
        let mut typed = inputs
            .typed
            .iter()
            .map(|(name, term)| {
                let kast = k_rust::kast::json::to_string(term)
                    .expect("KAST JSON writes every term (`to_string` has no failing path)");
                (name.clone(), sha256(kast.as_bytes()).to_string())
            })
            .collect::<Vec<_>>();
        typed.sort();
        payload["typed"] = typed
            .into_iter()
            .map(|(name, kast_sha256)| json!({"name": name, "kast_sha256": kast_sha256}))
            .collect();
    }
    if !inputs.defaults.is_empty() {
        let mut defaults = inputs
            .defaults
            .iter()
            .map(|(name, pattern)| {
                (
                    name.clone(),
                    sha256(pattern.to_string().as_bytes()).to_string(),
                )
            })
            .collect::<Vec<_>>();
        defaults.sort();
        payload["defaults"] = defaults
            .into_iter()
            .map(|(name, kore_sha256)| json!({"name": name, "kore_sha256": kore_sha256}))
            .collect();
    }
    payload
}

/// The program digest of README 5.3; `inputs` are the program's inputs as read for admission
/// (`admit::ProgramInputs::read`).
pub fn program_digest(program: &Program, inputs: &CaseInputs) -> Sha256Digest {
    payload_digest(
        PROGRAM_DOMAIN,
        canonical_json(&program_payload(program, inputs)).as_bytes(),
    )
}

/// Domain of the execution digest: the loaded definition without positions ([`execution_digest`]).
pub const EXECUTION_DOMAIN: &str = "kink-flow/execution/v1";
/// The kind of an execution digest that exists ([`execution_digest`]); its fallback's kind is
/// [`SPEC_DOMAIN`].
pub const EXECUTION_DIGEST_KIND: &str = EXECUTION_DOMAIN;
/// Domain of the digest of a tier-1 context, which names its directory under `outcomes/`.
pub const OUTCOME_CONTEXT_DOMAIN: &str = "kink-flow/outcome-context/v2";
/// Domain of a mutation's position-free identity (flow README 7.5.4).
pub const MUTATION_IDENTITY_DOMAIN: &str = "kink-flow/mutation-identity/v1";
/// The classifier of every flow campaign, as the tier-1 context names it.
pub const CLASSIFIER: &str = "all-normal";

/// The digest of what a specification's execution depends on, with its kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionDigest {
    pub kind: &'static str,
    pub digest: Sha256Digest,
}

impl ExecutionDigest {
    /// `{kind, digest}`.
    pub fn value(&self) -> Value {
        json!({"kind": self.kind, "digest": self.digest.to_string()})
    }
}

/// The SHA-256 of the KAST JSON (k-rust `definition::json::to_string`) of `definition`, whose
/// attribute lists the caller has already stripped of [`POSITION_KEYS`]; `None` when it does not
/// encode.
fn wrapper_sha256(definition: &Definition) -> Option<String> {
    k_rust::definition::json::to_string(definition)
        .ok()
        .map(|text| sha256(text.as_bytes()).to_string())
}

/// `attributes` without [`POSITION_KEYS`].
fn without_positions(attributes: &Attributes) -> Attributes {
    let mut attributes = attributes.clone();
    for key in POSITION_KEYS {
        attributes.remove(key.as_str());
    }
    attributes
}

/// The position-free reading of a loaded definition: `{main_module, attributes, modules}`, where
/// `attributes` is the SHA-256 of the definition's attribute list without [`POSITION_KEYS`] and
/// each module, in definition order, is `{header, sentences}`: `header` the SHA-256 of the module
/// with no sentences (its name, imports and attributes without [`POSITION_KEYS`]), each held in an
/// otherwise empty definition as kink-patch's `fingerprint_payload` holds a sentence, and
/// `sentences`, in module order, each `{fingerprint, located, builtin_source}`: its kink-patch
/// [`SentenceFingerprint`] (the reading tier 1's mutation identity uses), whether it has a
/// `location`, and its `source` verbatim when that starts with one of `builtin_prefixes`, else
/// null. Order is kept: execution reads it (strategy, equations of one priority, leaf order, what
/// a work bound reaches). `None` when a sentence has no fingerprint (a context alias) or an
/// attribute list does not encode.
pub fn definition_value(definition: &Definition, builtin_prefixes: &[String]) -> Option<Value> {
    let attributes = wrapper_sha256(&Definition {
        main_module: String::new(),
        modules: Vec::new(),
        attributes: without_positions(&definition.attributes),
    })?;
    let modules = definition
        .modules
        .iter()
        .map(|module| {
            let header = wrapper_sha256(&Definition {
                main_module: String::new(),
                modules: vec![FlatModule {
                    name: module.name.clone(),
                    imports: module.imports.clone(),
                    local_sentences: Vec::new(),
                    attributes: without_positions(&module.attributes),
                }],
                attributes: Attributes::default(),
            })?;
            let sentences = module
                .local_sentences
                .iter()
                .map(|sentence| {
                    let attributes = sentence.attributes();
                    let builtin_source = attributes.source().filter(|source| {
                        builtin_prefixes
                            .iter()
                            .any(|prefix| source.starts_with(prefix.as_str()))
                    });
                    Some(json!({
                        "fingerprint": SentenceFingerprint::of(sentence).ok()?.to_string(),
                        "located": attributes.location().is_some(),
                        "builtin_source": builtin_source,
                    }))
                })
                .collect::<Option<Vec<_>>>()?;
            Some(json!({"header": header, "sentences": sentences}))
        })
        .collect::<Option<Vec<_>>>()?;
    Some(json!({
        "main_module": definition.main_module,
        "attributes": attributes,
        "modules": modules,
    }))
}

/// The builtin source prefixes the execution payload reads a sentence's `source` against: the
/// union of k-rust's default compile options' (kink-patch's reading, `authored_sentences`) and
/// the specification's compile's (kink-native's), sorted, so that each reading of a sentence's
/// origin is a function of the payload whichever list it uses.
fn builtin_prefixes(spec: &AdmittedSpec) -> Vec<String> {
    let mut prefixes = k_rust::kompile::CompileOptions::default().builtin_source_prefixes;
    prefixes.extend(
        spec.compiled
            .compile_options()
            .builtin_source_prefixes
            .iter()
            .cloned(),
    );
    prefixes.sort();
    prefixes.dedup();
    prefixes
}

/// The payload of the execution digest of the admitted `spec`: `{k_rust_revision, profile,
/// main_module, syntax_module, definition}`, plus `assumed` when `[spec] assume_joined` is not
/// empty, `result_cells` (sorted) when the projections narrow the record and `hook_modules`
/// ([`hook_modules_member`]) when the manifest names modules; `None` when [`definition_value`]
/// is `None`.
///
/// - `syntax_module` is the module the loader resolved, which programs are parsed in.
/// - `definition` is [`definition_value`] of the loaded baseline, which also holds every
///   `unobservable` declaration (an attribute, inside a fingerprint) and the syntax definition
///   program text is parsed with.
/// - `assumed` is the sorted identities (kink-native `NamedFinding::identity`: each finding's
///   name in the K spelling, its kind, sentences and the digest of its compiled sentences) of the
///   baseline's findings an `assume_joined` name assumes. A name holds no source position, so a
///   line inserted above the named equations leaves the member as it was; a name that is not
///   an undecided finding's refuses the specification at admission, before any store is read.
/// - `result_cells` is the specification digest's member, with its presence rule.
/// - `hook_modules` is the specification digest's member, with its presence rule: the loaded
///   definition names a module's namespace, never the module, so the definition alone does not
///   determine what its hooks compute.
///
/// The entry, the include directories, the Markdown selector and the file list are not members:
/// they decide which definition is loaded, and the loaded definition is the member.
pub fn execution_payload(manifest: &FlowManifest, spec: &AdmittedSpec) -> Option<Value> {
    let definition = definition_value(spec.loaded.baseline.definition(), &builtin_prefixes(spec))?;
    let mut payload = json!({
        "k_rust_revision": K_RUST_REVISION,
        "profile": SolverProfile::BUILD.name(),
        "main_module": manifest.spec.main_module,
        "syntax_module": spec.loaded.syntax_module(),
        "definition": definition,
    });
    if !manifest.spec.assume_joined.is_empty() {
        let mut assumed = spec
            .data
            .findings()
            .into_iter()
            .filter(|finding| finding.assumed)
            .map(|finding| finding.identity)
            .collect::<Vec<_>>();
        assumed.sort();
        payload["assumed"] = json!(assumed);
    }
    if let Some(mut cells) = manifest.record_cell_names() {
        cells.sort();
        cells.dedup();
        payload["result_cells"] = json!(cells);
    }
    if let Some(modules) = hook_modules_member(manifest) {
        payload["hook_modules"] = modules;
    }
    Some(payload)
}

/// The execution digest of the admitted specification (flow README 5.3 and 7.5.3): what a
/// baseline or mutant run, and every judgement kink makes of it, depends on. It keys the result
/// cache, tier 1 and the pattern cache; it is computed once per command (`results::update_results`)
/// and passed to everything else that needs it.
///
/// It is `payload_digest(EXECUTION_DOMAIN, canonical JSON of execution_payload)`, kind
/// [`EXECUTION_DOMAIN`]; when there is no payload, the exact specification digest, kind
/// [`SPEC_DOMAIN`], which only costs misses.
///
/// **Why a store may answer under it.** A stored value stands for a recomputation when its key
/// names every input it depends on. With this digest "the same inputs" means the same loaded
/// definition up to positions instead of the same bytes, which rests on three premises:
///
/// - P1 (k-rust, compile): for one build compiling is deterministic, and positions and source
///   names reach `definition.kore` only through its `Source` and `Location` attributes. So two
///   loaded definitions equal up to [`POSITION_KEYS`] compile to KORE definitions equal up to
///   those attributes, the baseline's and, since a mutant is the baseline with sentences replaced
///   or deleted, every mutant's.
/// - P2 (k-rust, execution digest): KORE definitions equal up to `Source` and `Location` give
///   equal results outside k-rust's Execute exclusions (which no stored value comes from:
///   `results::HostDependence`), except in texts that cite a position.
/// - P3 (kink): kink's judgement reads a sentence's origin only as two facts, whether it is
///   located and whether its source is builtin (with one exact builtin file name, kink-patch's
///   cell-frame reading), both members here. Every other read of a position in kink is
///   presentation (rule rows, which documents render from the current load), a memo value or
///   mutation resolution, none of which is keyed by this digest. A new read of a position in a
///   judgement breaks this premise.
///
/// The digest is a congruence for tier 1, as README 7.5.4 requires: a mutation's identity
/// addresses a sentence by fingerprint and occurrence and requires a replacement to keep the
/// addressed sentence's position attributes, so two baselines with one digest give, after one
/// position-free replacement or deletion, mutants equal up to [`POSITION_KEYS`], and P1-P3 apply
/// to them. k-rust's own KORE execution digest is not such a congruence (compiling maps several
/// definitions to one KORE definition), and it cannot see K-level content that is not emitted to
/// KORE, such as which cells are `unobservable`. A failed premise shows as a `--verify`
/// mismatch, never silently: `results --verify` and `run --verify` re-derive every stored value
/// from the current bytes.
pub fn execution_digest(manifest: &FlowManifest, spec: &AdmittedSpec) -> ExecutionDigest {
    match execution_payload(manifest, spec) {
        Some(payload) => ExecutionDigest {
            kind: EXECUTION_DIGEST_KIND,
            digest: payload_digest(EXECUTION_DOMAIN, canonical_json(&payload).as_bytes()),
        },
        None => ExecutionDigest {
            kind: SPEC_DOMAIN,
            digest: spec_digest(manifest, &spec.loaded.files),
        },
    }
}

/// The execution digest of the admitted specification with no projection in it: the payload of
/// [`execution_digest`] without `result_cells`, which names what the second slot compares (a
/// projection, gate G4), not what a run is. It keys the mutant ends store
/// ([`crate::mutant_ends`]), whose records are the same whatever cells a projection compares; the
/// definition, with its `unobservable` declarations, stays in it. Without a payload it is the
/// specification digest, as [`execution_digest`]'s fallback is, which only costs misses.
pub fn ends_execution_digest(manifest: &FlowManifest, spec: &AdmittedSpec) -> ExecutionDigest {
    match execution_payload(manifest, spec) {
        Some(mut payload) => {
            if let Some(payload) = payload.as_object_mut() {
                payload.remove("result_cells");
            }
            ExecutionDigest {
                kind: EXECUTION_DIGEST_KIND,
                digest: payload_digest(EXECUTION_DOMAIN, canonical_json(&payload).as_bytes()),
            }
        }
        None => ExecutionDigest {
            kind: SPEC_DOMAIN,
            digest: spec_digest(manifest, &spec.loaded.files),
        },
    }
}

/// The members of a tier-1 context ([`outcome_context`]) that name a projection: the slots, the
/// cells the second leaves out, and a front end's kill evidence. None of them is an input of a
/// run.
pub const PROJECTION_MEMBERS: [&str; 3] = ["oracles", "not_compared", "evidence"];

/// The context of the mutant ends store ([`crate::mutant_ends`]): the tier-1 context `outcome`
/// with its [`PROJECTION_MEMBERS`] removed, its `outcome_schema` replaced by `ends_schema`
/// ([`crate::mutant_ends::MUTANT_ENDS_VERSION`]) and its execution digest by `execution`
/// ([`ends_execution_digest`]). Members are removed rather than selected, so a member a later
/// change adds to the tier-1 context keys the ends too: an input of the run is then named, and a
/// further projection member only costs misses.
pub fn mutant_ends_context(outcome: &Value, execution: ExecutionDigest) -> Value {
    let mut context = outcome.clone();
    if let Some(members) = context.as_object_mut() {
        for member in PROJECTION_MEMBERS {
            members.remove(member);
        }
        // The store the context is of, so its digest is never an outcome context's.
        members.insert(
            "ends_schema".into(),
            json!(crate::mutant_ends::MUTANT_ENDS_SCHEMA),
        );
        members.insert("execution_digest".into(), execution.value());
    }
    context
}

/// The tier-1 context (flow README 7.5.3, "The key"): every component of the key except the
/// mutation and the program, shared by every mutation of one command. `result` is what the
/// programs' second slot compares: the context names the slots, and the cells left out when
/// there are any. The execution digest already holds every `unobservable` declaration and
/// the cells the projections keep; the cells left out are named here too, so that the context says on its face
/// which projection an outcome was decided for. `stop` is the manifest's stop
/// (`FlowManifest::stop_value`: its rules, its count, each program's own count and, under
/// `[stop] when`, the condition's identity: its observer's Definition IR digest, the function and
/// the cells), on which every end a run reaches depends; absent without one, so a context without
/// a stop is the context it was before stops existed, and a stop without a condition names no
/// `when`, so its context is the one it was before conditions existed. `evidence` is a front end's kill evidence's format and further
/// inputs (`Renderer::evidence`, `{format, identity}`), on which the evidence a `killed` record
/// stores depends: absent for kink's own evidence, so a store written with one renderer, or with
/// one renderer over other names, never serves another's evidence, and a context without a front
/// end's renderer is the context it was before renderers existed. `observe` is the manifest's
/// observation declaration (`FlowManifest::observe_value`: each point class's rules, sides, cells
/// and stuttering mode, each log's cell and classes), on which every observation outcome depends;
/// absent without one, so a context without `[observe]` is the context it was before
/// observations existed.
#[allow(clippy::too_many_arguments)]
pub fn outcome_context(
    evaluation: Sha256Digest,
    execution: ExecutionDigest,
    budget: Budget,
    result: &ResultProjection,
    stop: Option<&Value>,
    evidence: Option<&Value>,
    observe: Option<&Value>,
) -> Value {
    // The budget object of the result key, so both keys name the same bounds. The mutants' work
    // budget (`[budget] work_factor`, a bound of polls) is not in it (FB45-KINK): each record
    // names the bound of polls its run was made under and serves exactly the bounds under which a
    // request makes that run (`outcomes::RunPolls::serves`).
    let budget = budget_value(budget);
    let mut context = json!({
        // The evaluation identity (`crate::evaluation`, 2026-11-30): the code that computes an
        // outcome, in place of the executable's digest.
        "evaluation": evaluation.to_string(),
        // kink's semantics identity (kink-campaign `identity`, packet CACHE-ID): the k-rust
        // revision, the result schema, claim removal (re-pin R0c-fix-2), the consistency check
        // (R0c-fix-3), the compiled reading of an edit (R0c-fix-4), the definition exclusions
        // (R0-tail), patch admission (L2-2-fix-1), the execution request (L1-1) and the coverage
        // reading. `evaluation` (`crate::evaluation`) changes with every change of the code that
        // computes an outcome and guards all verdict code, versioned or not; the identity names the versioned algorithms
        // an outcome rests on, so a context says which of them a stale one predates.
        "kink": kink_campaign::kink_identity(),
        "profile": SolverProfile::BUILD.name(),
        "execution_digest": execution.value(),
        "budget": budget,
        "oracles": result.slots(),
        "classifier": CLASSIFIER,
        // No schedule: a record is the outcome of one executed test, and the schedule decides
        // only whether a test is executed, never its request, sides or slots, so one store
        // serves the first-kill search and `run --full` (search.rs module documentation).
    });
    // Absent when nothing is left out, so a whole-term context is unchanged.
    if result.cells().is_some() {
        context["not_compared"] = json!(result.not_compared);
    }
    if let Some(stop) = stop {
        context["stop"] = stop.clone();
    }
    if let Some(evidence) = evidence {
        context["evidence"] = evidence.clone();
    }
    if let Some(observe) = observe {
        context["observe"] = observe.clone();
    }
    context
}

/// The digest of a tier-1 context: `payload_digest("kink-flow/outcome-context/v2", canonical
/// JSON)`.
pub fn context_sha256(context: &Value) -> Sha256Digest {
    payload_digest(OUTCOME_CONTEXT_DOMAIN, canonical_json(context).as_bytes())
}

/// The tier-1 context `context` naming the ends the flow declares incomplete, `items`, in the
/// order written (`incomplete_ends`): kink-campaign's ticket rule makes every pair with a side at
/// one unknown (a8's ruling, 2026-12-01: a ticket answer is never a kill), so an outcome depends
/// on them, and a `killed` record decided before the rule, or under other declarations, must not
/// decide. Unchanged where `items` is empty, so a flow that declares no incomplete end keeps its
/// context's bytes, digest and records. The mutant ends store's context, which removes only the
/// projection members ([`mutant_ends_context`]), names them too.
pub fn with_incomplete_ends(context: &mut Value, items: &[&str]) {
    if !items.is_empty() {
        context["incomplete_ends"] = json!(items);
    }
}

/// The tier-1 context `context` naming the programs that owe a value, `owed` (`[owed]`; a8's
/// ruling Q30, 2026-12-09), by the number and the digest of their sorted ids:
/// `owed: {programs, sha256}`, the digest `payload_digest("kink-flow/owed-programs/v1", canonical
/// JSON array of the ids)`. kink-campaign's ticket rule compares a mutant's ticket against the
/// baseline's value as any pair on such a program, so an outcome depends on the set. The caller
/// adds it only where the flow declares `[owed]`, so a flow without it keeps its context's bytes,
/// digest and records. The mutant ends store's context, which removes only the projection members
/// ([`mutant_ends_context`]), names it too, since an ends record keeps the pair's causes.
pub fn with_owed(context: &mut Value, owed: &std::collections::BTreeSet<String>) {
    context["owed"] = json!({
        "programs": owed.len(),
        "sha256": payload_digest(OWED_PROGRAMS_DOMAIN, canonical_json(&json!(owed)).as_bytes())
            .to_string(),
    });
}

/// The domain of [`with_owed`]'s digest of the programs that owe a value.
pub const OWED_PROGRAMS_DOMAIN: &str = "kink-flow/owed-programs/v1";

/// The tier-1 context `context` naming the programs judged by their ruling, `ruled` (`[ruled]`,
/// [`crate::manifest::RuledSection`]), by the number and the digest of their sorted ids:
/// `ruled: {programs, sha256}`, as [`with_owed`] names the owed ones. Such a program is outside
/// O, and kink-campaign's ticket rule leaves its pairs to the waived phase (`search::waived`), so
/// its outcome record holds a difference the ticket rule would have made unknown in O: a record
/// decided under another set must not decide. The caller adds it only where the flow declares
/// `[ruled]`, so a flow without it keeps its context's bytes, digest and records.
pub fn with_ruled(context: &mut Value, ruled: &std::collections::BTreeSet<String>) {
    context["ruled"] = json!({
        "programs": ruled.len(),
        "sha256": payload_digest(RULED_PROGRAMS_DOMAIN, canonical_json(&json!(ruled)).as_bytes())
            .to_string(),
    });
}

/// The domain of [`with_ruled`]'s digest of the programs judged by their ruling.
pub const RULED_PROGRAMS_DOMAIN: &str = "kink-flow/ruled-programs/v1";

/// The position-free identity of a resolved mutation's patch against `baseline` (flow README
/// 7.5.4): `payload_digest("kink-flow/mutation-identity/v1", canonical JSON of {edits})`, one
/// entry `{op, module, target, occurrence, replacement}` per edit, sorted by (module, target,
/// occurrence, op). `target` is the edit's pin (the addressed sentence's fingerprint),
/// `occurrence` the number of sentences of that module before it with the same fingerprint
/// (two identical rules share a fingerprint), and `replacement` the replacement's fingerprint
/// or null for a deletion.
///
/// Within one baseline it names exactly one patch: the occurrence separates identical rules,
/// the fingerprint is the replacement's whole content except its position attributes, and
/// those must be the addressed sentence's (checked here, which also closes `InputAddresses`,
/// the one position key kink-patch does not check). `None` (the mutation then bypasses tier 1)
/// for any other edit kind, an unpinned or stale patch, a sentence without a fingerprint, or a
/// replacement whose ten position attributes differ from the addressed sentence's. Across
/// baselines it is only meaningful together with the execution digest.
pub fn mutation_identity(baseline: &Baseline, patch: &Patch) -> Option<Sha256Digest> {
    if !patch.is_pinned() {
        return None;
    }
    let mut edits = Vec::with_capacity(patch.edits().len());
    for edit in patch.edits() {
        let (op, at, replacement) = match edit {
            Edit::ReplaceSentence { at, replacement } => {
                ("replace-sentence", at, Some(replacement))
            }
            Edit::DeleteSentence { at } => ("delete-sentence", at, None),
            _ => return None,
        };
        let original = baseline.sentence(at)?;
        let target = *patch.pins().get(at)?;
        if SentenceFingerprint::of(original).ok()? != target {
            return None;
        }
        let replacement = match replacement {
            None => Value::Null,
            Some(replacement) => {
                for key in POSITION_KEYS {
                    if replacement.attributes().get(key.as_str())
                        != original.attributes().get(key.as_str())
                    {
                        return None;
                    }
                }
                json!(SentenceFingerprint::of(replacement).ok()?.to_string())
            }
        };
        let module = baseline
            .definition()
            .modules
            .iter()
            .find(|module| module.name == at.module)?;
        let before = module
            .local_sentences
            .get(..usize::try_from(at.index).ok()?)?;
        let occurrence = before
            .iter()
            .filter(|sentence| SentenceFingerprint::of(sentence).ok() == Some(target))
            .count();
        edits.push((
            (at.module.clone(), target.to_string(), occurrence, op),
            replacement,
        ));
    }
    edits.sort_by(|left, right| left.0.cmp(&right.0));
    let edits = edits
        .into_iter()
        .map(|((module, target, occurrence, op), replacement)| {
            json!({
                "op": op,
                "module": module,
                "target": target,
                "occurrence": occurrence,
                "replacement": replacement,
            })
        })
        .collect::<Vec<_>>();
    Some(payload_digest(
        MUTATION_IDENTITY_DOMAIN,
        canonical_json(&json!({"edits": edits})).as_bytes(),
    ))
}

/// The tier-1 identity of a resolved mutation: its patch's [`mutation_identity`], wrapped as
/// `{reparsed: identity}` (same domain) for a rule mutation whose cases are parsed again because
/// it edits a macro rule (`ResolvedMutation::writes_macro_rule`, PJ-35). Such a mutation's run of
/// a case its mutant parses apart starts from the mutant's configuration, where a run made
/// before PJ-35 started from the specification's under the plain identity; the wrapped identity
/// keeps those older records from being served. A grammar mutation was never run otherwise, so it
/// keeps the plain identity.
pub fn resolved_identity(
    baseline: &Baseline,
    resolved: &crate::mutation::ResolvedMutation,
) -> Option<Sha256Digest> {
    let identity = mutation_identity(baseline, &resolved.patch)?;
    if resolved.writes_macro_rule() && !resolved.is_grammar() {
        return Some(payload_digest(
            MUTATION_IDENTITY_DOMAIN,
            canonical_json(&json!({"reparsed": identity.to_string()})).as_bytes(),
        ));
    }
    Some(identity)
}

#[cfg(test)]
mod tests {
    //! hook-modules HM-41a: the hook modules a manifest names are members of the specification
    //! and execution payloads by identity, sorted, and absent without modules.

    use super::{
        SPEC_DOMAIN, context_sha256, hook_modules_member, mutant_ends_context, spec_digest,
        spec_payload, with_incomplete_ends,
    };
    use crate::manifest::FlowManifest;
    use kink_native::{K_RUST_REVISION, execution::SolverProfile};
    use kink_patch::{canonical_json, payload_digest, sha256};
    use serde_json::json;
    use std::{fs, path::PathBuf};

    const SPEC: &str = "[spec]\nentry = \"main.k\"\nmain_module = \"MAIN\"\n";

    /// A fresh directory of this test process for the test `name`, holding `files`.
    fn directory(name: &str, files: &[(&str, &[u8])]) -> PathBuf {
        let dir = std::env::temp_dir()
            .join(format!("kink-flow-digest-unit-{}", std::process::id()))
            .join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        for (path, bytes) in files {
            fs::write(dir.join(path), bytes).unwrap();
        }
        dir
    }

    /// The manifest `SPEC` with `[spec] hook_modules = modules`, decoded in `dir`.
    fn with_modules(dir: &std::path::Path, modules: &[&str]) -> FlowManifest {
        let list = modules
            .iter()
            .map(|path| format!("{path:?}"))
            .collect::<Vec<_>>()
            .join(", ");
        FlowManifest::decode(&format!("{SPEC}hook_modules = [{list}]\n"), dir).unwrap()
    }

    /// A specification without modules has the payload, and so the digest, it had before
    /// modules existed: built here member by member from the manifest's values, the key every
    /// store written before HM-41a was keyed by.
    #[test]
    fn a_specification_without_modules_keeps_its_digest() {
        let dir = directory("plain", &[]);
        let plain = FlowManifest::decode(SPEC, &dir).unwrap();
        assert!(plain.hook_modules.is_empty());
        assert_eq!(hook_modules_member(&plain), None);
        let before = json!({
            "k_rust_revision": K_RUST_REVISION,
            "profile": SolverProfile::BUILD.name(),
            "entry": "main.k",
            "main_module": "MAIN",
            "syntax_module": null,
            "md_selector": "k",
            "include_dirs": ["."],
            "files": [],
        });
        assert_eq!(spec_payload(&plain, &[]), before);
        assert_eq!(
            spec_digest(&plain, &[]),
            payload_digest(SPEC_DOMAIN, canonical_json(&before).as_bytes())
        );
        // An empty list is no module.
        assert_eq!(
            spec_digest(&with_modules(&dir, &[]), &[]),
            spec_digest(&plain, &[])
        );
    }

    /// A module is a member by its identity, the SHA-256 of its bytes; two different modules give
    /// two digests, and a module whose bytes change changes the digest, so every store keyed on
    /// it misses.
    #[test]
    fn a_module_and_its_bytes_are_in_the_digest() {
        let dir = directory("bytes", &[("a.wasm", b"\0asm one")]);
        let plain = FlowManifest::decode(SPEC, &dir).unwrap();
        let one = with_modules(&dir, &["a.wasm"]);
        assert_eq!(one.hook_modules[0].sha256, sha256(b"\0asm one"));
        assert_eq!(
            spec_payload(&one, &[])["hook_modules"],
            json!([{"sha256": sha256(b"\0asm one").to_string()}])
        );
        assert_ne!(spec_digest(&one, &[]), spec_digest(&plain, &[]));
        fs::write(dir.join("a.wasm"), b"\0asm two").unwrap();
        let two = with_modules(&dir, &["a.wasm"]);
        assert_ne!(spec_digest(&two, &[]), spec_digest(&one, &[]));
        assert_ne!(spec_digest(&two, &[]), spec_digest(&plain, &[]));
        // Without the member the two payloads are equal: the bytes are the only difference.
        let strip = |manifest: &FlowManifest| {
            let mut payload = spec_payload(manifest, &[]);
            payload.as_object_mut().unwrap().remove("hook_modules");
            payload
        };
        assert_eq!(strip(&one), strip(&two));
        assert_eq!(strip(&one), spec_payload(&plain, &[]));
    }

    /// Neither the order the modules are written in nor the paths they are read from is an input:
    /// the member is the sorted identities.
    #[test]
    fn module_order_and_paths_are_not_in_the_digest() {
        let dir = directory(
            "order",
            &[
                ("a.wasm", b"\0asm alpha"),
                ("b.wasm", b"\0asm beta"),
                ("c.wasm", b"\0asm beta"),
            ],
        );
        let forward = with_modules(&dir, &["a.wasm", "b.wasm"]);
        let backward = with_modules(&dir, &["b.wasm", "a.wasm"]);
        assert_eq!(forward.hook_modules[0].path, "a.wasm");
        assert_eq!(backward.hook_modules[0].path, "b.wasm");
        assert_eq!(spec_digest(&forward, &[]), spec_digest(&backward, &[]));
        let moved = with_modules(&dir, &["c.wasm", "a.wasm"]);
        assert_eq!(spec_digest(&moved, &[]), spec_digest(&forward, &[]));
        let mut identities = [sha256(b"\0asm alpha"), sha256(b"\0asm beta")]
            .map(|digest| digest.to_string())
            .to_vec();
        identities.sort();
        assert_eq!(
            hook_modules_member(&backward),
            Some(json!([
                {"sha256": identities[0]},
                {"sha256": identities[1]},
            ]))
        );
        // One module fewer is another specification.
        assert_ne!(
            spec_digest(&with_modules(&dir, &["a.wasm"]), &[]),
            spec_digest(&forward, &[])
        );
    }

    /// The declaration's errors: a path written twice, a file that cannot be read, a path that
    /// leaves the manifest's directory, and the key beside `spec.krs`, whose front end supplies
    /// the definition.
    #[test]
    fn a_malformed_module_list_is_refused_at_decode() {
        let dir = directory("errors", &[("a.wasm", b"\0asm")]);
        let error = |text: &str| FlowManifest::decode(text, &dir).unwrap_err().to_string();
        assert!(
            error(&format!("{SPEC}hook_modules = [\"a.wasm\", \"a.wasm\"]\n"))
                .starts_with("spec.hook_modules[1]")
        );
        assert!(
            error(&format!("{SPEC}hook_modules = [\"missing.wasm\"]\n"))
                .starts_with("spec.hook_modules[0]")
        );
        assert!(
            error(&format!("{SPEC}hook_modules = [\"../a.wasm\"]\n"))
                .starts_with("spec.hook_modules[0]")
        );
        assert!(
            error(&format!("{SPEC}hook_modules = \"a.wasm\"\n")).starts_with("spec.hook_modules")
        );
        let krs =
            "[spec]\nkrs = { package = \"p\", definition = \"d\" }\nhook_modules = [\"a.wasm\"]\n";
        assert!(
            crate::manifest::ManifestFile::decode(krs, &dir)
                .unwrap_err()
                .to_string()
                .starts_with("spec.hook_modules")
        );
    }

    /// Admission loads a manifest's modules before anything else (stage `hook-modules`), so a
    /// file that is no module the loader admits refuses it there, reason `refused`, and its
    /// record names each module by path and identity whether or not it is admitted; a manifest
    /// without modules has a record without the member. (Until HM-41c admission refused every
    /// module, reason `unsupported`; tests/all/hook_modules.rs admits a valid one.)
    #[test]
    fn admission_loads_modules_and_its_record_names_them() {
        let dir = directory("admission", &[("a.wasm", b"\0asm one")]);
        let (record, admitted) = crate::admit::admit_spec(&with_modules(&dir, &["a.wasm"]));
        assert!(admitted.is_none());
        let refusal = record.refusal.as_ref().unwrap();
        assert_eq!(
            (refusal.stage.as_str(), refusal.reason.as_str()),
            ("hook-modules", "refused")
        );
        assert!(refusal.detail.contains("a.wasm"), "{}", refusal.detail);
        assert_eq!(
            record.value()["hook_modules"],
            json!([{"name": "a.wasm", "sha256": sha256(b"\0asm one").to_string()}])
        );
        let plain = FlowManifest::decode(SPEC, &dir).unwrap();
        let (record, _) = crate::admit::admit_spec(&plain);
        assert!(record.value().get("hook_modules").is_none());
        assert_ne!(
            record.refusal.map(|refusal| refusal.stage),
            Some("hook-modules".into())
        );
    }

    /// The keys of the outcome cache and every other store built on the execution digest name
    /// the modules too: over calc's admitted specification, the execution payload and digest,
    /// the mutant ends' digest and the tier-1 context's digest each differ with a module from
    /// without, differ between two module contents, do not depend on the modules' order, and
    /// are unchanged by an empty list. The modules are set on the admitted manifest's copy here
    /// (their bytes are no modules a loader admits): the keys are functions of the manifest's
    /// identities alone, whatever the admission loaded.
    #[test]
    fn the_execution_digest_and_the_outcome_context_name_the_modules() {
        use super::{
            EXECUTION_DIGEST_KIND, context_sha256, ends_execution_digest, execution_digest,
            execution_payload, outcome_context,
        };
        use crate::manifest::HookModule;
        std::thread::Builder::new()
            .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
            .spawn(|| {
                let dir = kink_patch::repo::kink_root().join("testdata/flow/calc");
                let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                assert!(manifest.hook_modules.is_empty());
                let (_, admitted) = crate::admit::admit_spec(&manifest);
                let (spec, _) = admitted.expect("calc is admitted");
                let with = |modules: &[(&str, &[u8])]| {
                    let mut other = manifest.clone();
                    other.hook_modules = modules
                        .iter()
                        .map(|(path, bytes)| HookModule {
                            path: (*path).to_owned(),
                            sha256: sha256(bytes),
                        })
                        .collect();
                    other
                };
                let build = sha256(b"kink build");
                let keys = |manifest: &FlowManifest| {
                    let execution = execution_digest(manifest, &spec);
                    assert_eq!(execution.kind, EXECUTION_DIGEST_KIND);
                    let context = outcome_context(
                        build,
                        execution,
                        manifest.budget,
                        &spec.result,
                        None,
                        None,
                        None,
                    );
                    (
                        execution.digest,
                        ends_execution_digest(manifest, &spec).digest,
                        context_sha256(&context),
                    )
                };
                let plain = keys(&manifest);
                assert_eq!(keys(&with(&[])), plain);
                assert!(
                    execution_payload(&manifest, &spec)
                        .unwrap()
                        .get("hook_modules")
                        .is_none()
                );
                let one = with(&[("a.wasm", b"\0asm one")]);
                assert_eq!(
                    execution_payload(&one, &spec).unwrap()["hook_modules"],
                    json!([{"sha256": sha256(b"\0asm one").to_string()}])
                );
                let (a, b) = (keys(&one), keys(&with(&[("a.wasm", b"\0asm two")])));
                for (name, left, right, other) in [
                    ("execution", plain.0, a.0, b.0),
                    ("mutant ends", plain.1, a.1, b.1),
                    ("outcome context", plain.2, a.2, b.2),
                ] {
                    assert_ne!(left, right, "{name}: a module is no input");
                    assert_ne!(right, other, "{name}: a module's bytes are no input");
                    assert_ne!(left, other, "{name}: a module is no input");
                }
                let pair = [("a.wasm", &b"\0asm one"[..]), ("b.wasm", &b"\0asm two"[..])];
                let forward = keys(&with(&pair));
                let backward = keys(&with(&[pair[1], pair[0]]));
                assert_eq!(forward, backward, "the modules' order is an input");
                assert_ne!(forward, a);
                // The path is no input: the same bytes read from another path give the same keys.
                assert_eq!(keys(&with(&[("elsewhere/c.wasm", b"\0asm one")])), a);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// A ticket answer is never a kill (a8's ruling, 2026-12-01): a `killed` record decided
    /// before kink-campaign's ticket rule, or under other incomplete-end declarations, must not
    /// decide, so the tier-1 context names the declarations (`incomplete_ends`) and its digest
    /// moves with them, the mutant ends store's with it; a flow that declares none keeps its
    /// context, digest and records.
    #[test]
    fn the_incomplete_end_declarations_move_the_tier_one_key() {
        let before = json!({"kink": "identity", "oracles": ["exit-stop", "whole-term"]});
        let mut none = before.clone();
        with_incomplete_ends(&mut none, &[]);
        assert_eq!(context_sha256(&none), context_sha256(&before));
        let mut ticketed = before.clone();
        with_incomplete_ends(&mut ticketed, &["unsupported"]);
        assert_eq!(ticketed["incomplete_ends"], json!(["unsupported"]));
        assert_ne!(context_sha256(&ticketed), context_sha256(&before));
        let mut other = before.clone();
        with_incomplete_ends(&mut other, &["pending"]);
        assert_ne!(context_sha256(&other), context_sha256(&ticketed));
        let execution = super::ExecutionDigest {
            kind: super::EXECUTION_DIGEST_KIND,
            digest: sha256(b"specification"),
        };
        assert_ne!(
            context_sha256(&mutant_ends_context(&ticketed, execution)),
            context_sha256(&mutant_ends_context(&before, execution)),
        );
    }
}
