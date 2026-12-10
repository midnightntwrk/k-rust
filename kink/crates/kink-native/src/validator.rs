//! Mutant validation: kink-patch application followed by k-rust compilation.
//!
//! A mutant is compiled from the relinked loaded definition (`Mutant::to_loaded`),
//! not re-loaded: a loaded definition cannot be fed back through `load_structured`.
//! A KRS route that binds a pre-load definition with the embedded prelude waits
//! for the Z3-free structured compile (KRS-owned `z3-free-structured-compile`):
//! without Z3 the prelude does not load.
//!
//! Compiling ahead (re-pin L1-3, [`NativeValidator::compile_ahead`]) is the only stage of kink
//! that runs on several threads, and a worker thread runs exactly two steps: relinking the
//! applied mutant ([`Mutant::to_loaded`], k-rust's `LoadedDefinition::with_definition`) and
//! compiling it (`compile_loaded_definition`). They are the only steps k-rust documents as
//! independent of the thread: they read only their arguments and no process-wide input, several
//! threads may run them at once on one shared loaded definition, each call returns what the same
//! call returns alone on one thread, and every compile stage runs on a stack sized from the
//! definition, so the artifacts do not depend on the calling thread's stack (k-rust 501f18b9
//! `docs/compatibility.md`, "Concurrency"; `crates/k-rust/tests/all/compile_concurrency.rs`).
//! Applying the patch (kink-patch [`apply`]) is not among them and runs on the calling thread, in
//! the order the patches are given: it types each edited rule with k-rust's
//! `SentenceTyper::typing_in`, whose recursion over the rule's terms is not stack-guarded and
//! which "Concurrency" does not cover, so on a worker's default stack a deep edited rule would
//! overflow it and abort the process where the calling thread's large stack succeeds (review
//! L1-3-1 D1). A compile refusal can depend on the calling thread's stack (a pass that needs a
//! segment past the stack limit, "Compile"), so only a successful compile is taken ahead: every
//! refusal comes from the calling thread, as without compiling ahead. Everything after compile
//! that loads a definition or runs the simplifier (the consistency check, every backend build,
//! every execution) depends on the stack of the thread that runs it and on what other threads
//! hold of the simplifier's process-wide stack budget ("Execute"), and stays on the calling
//! thread, one mutant at a time: callers compile a chunk ahead and join every worker before any
//! of it runs.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    num::NonZeroUsize,
    panic::{AssertUnwindSafe, catch_unwind},
    sync::{
        Arc, Mutex, OnceLock, PoisonError,
        atomic::{AtomicU64, AtomicUsize, Ordering},
    },
};

use k_rust::{
    backend::{Backend, BackendError, BackendOptions},
    definition::Definition,
    k_rust_backend::definition::BackendDefinition,
    kompile::{CompileError, CompileOptions, CompiledKoreArtifacts, compile_loaded_definition},
    kore::ast::Definition as KoreDefinition,
    outer::{LoadError, LoadedDefinition},
};
use kink_patch::{
    Baseline, ClaimSupport, Mutant, Patch, PatchFailure, SentenceOrigin, SentenceRef, Sha256Digest,
    apply,
};
use kink_pattern::SymbolSorts;

use crate::HookModules;
use crate::consistency::CompiledEquations;
use crate::coverage::RuleAuthors;
use crate::data::{DataFacts, Freezers};
use crate::exclusion::DefinitionExclusions;
use crate::representation::{RepresentationError, validate_representation};

/// Typed failure to compile the native baseline. No staged output is published.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeFailure {
    Compilation { stage: &'static str, detail: String },
}

impl fmt::Display for NativeFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Compilation { stage, detail } => {
                write!(
                    formatter,
                    "native compilation stage {stage:?} failed: {detail}"
                )
            }
        }
    }
}

impl std::error::Error for NativeFailure {}

/// An immutable loaded baseline and the compile options every side uses.
///
/// It also holds the memoised result of [`NativeValidator::compile_baseline`]. A clone
/// carries the result its source already holds, which is the compile of the same
/// baseline under the same options. It holds the mutants compiled ahead
/// ([`NativeValidator::compile_ahead`]) too; a clone starts without them. It also memoises two
/// reads of the compiled baseline that are functions of its KORE texts alone, once each read
/// succeeded: its equations ([`NativeValidator::baseline_equations`]) and its representation
/// check ([`NativeValidator::baseline_representation`]); a clone carries what its source holds.
/// It memoises the reads of the compiled baseline every runtime of it makes, also once each read
/// succeeded: those of its KORE text ([`NativeValidator::baseline_kore`]) and those of each load
/// of it that met no stack stop ([`NativeValidator::baseline_load_reads`]); a clone carries them.
/// It keeps the compiled baseline itself behind an [`Arc`] ([`NativeValidator::shared_baseline`]),
/// and memoises the reads every call of a campaign makes of it or of the baseline alone: its
/// `kore_sha256` ([`NativeValidator::baseline_kore_sha256`]), its rule authors
/// ([`NativeValidator::baseline_rule_authors`]) and the baseline's claim support
/// ([`NativeValidator::baseline_claim_support`]); a clone carries them. It memoises, as it does a
/// load's reads, two more reads of a load of the compiled baseline that met no stack stop: its
/// plain symbols without a one-value fact ([`NativeValidator::baseline_plain`]) and its data
/// facts under each set of assumed names ([`NativeValidator::baseline_data_facts`]); a clone
/// carries them.
#[derive(Debug)]
pub struct NativeValidator {
    baseline: Baseline,
    options: CompileOptions,
    /// The hook modules every side is compiled and loaded with
    /// ([`NativeValidator::bind_with_hook_modules`]); `None` for the default table.
    hooks: Option<HookModules>,
    compiled_baseline: OnceLock<Result<Arc<ValidatedDefinition>, NativeFailure>>,
    /// The compiled baseline's `kore_sha256`, once computed
    /// ([`NativeValidator::baseline_kore_sha256`]).
    baseline_digest: OnceLock<Sha256Digest>,
    /// The compiled baseline's rule authors, once read
    /// ([`NativeValidator::baseline_rule_authors`]).
    baseline_authors: OnceLock<Arc<RuleAuthors>>,
    /// The baseline's claim support, once read ([`NativeValidator::baseline_claim_support`]).
    baseline_support: OnceLock<Arc<ClaimSupport>>,
    /// The compiled baseline's equations, once read ([`NativeValidator::baseline_equations`]).
    /// A lock, not a `OnceLock`: the first caller reads them while the others wait, so threads
    /// that ask at once do not each internalize the baseline again.
    baseline_equations: Mutex<Option<Arc<CompiledEquations>>>,
    /// Set once the compiled baseline's representation check passed
    /// ([`NativeValidator::baseline_representation`]).
    baseline_representation: OnceLock<()>,
    /// The compiled baseline's KORE reads, once made ([`NativeValidator::baseline_kore`]). A
    /// lock for the reason [`Self::baseline_equations`] is one.
    baseline_kore: Mutex<Option<Arc<KoreReads>>>,
    /// Internalized baseline definitions (loaded in `CheckScope::All`, zero load stack stops)
    /// and their shared `RunWatchCache`, keyed by module name
    /// ([`NativeValidator::baseline_definition`]).
    baseline_definitions: Mutex<Vec<BaselineDefinition>>,
    /// The reads of the compiled baseline's loads that met no stack stop, by the module and the
    /// solver options of the load ([`NativeValidator::baseline_load_reads`]).
    baseline_loads: Mutex<Vec<(String, BackendOptions, Arc<LoadReads>)>>,
    /// The plain symbols without a one-value fact of the compiled baseline's loads that met no
    /// stack stop, by the module and the solver options of the load
    /// ([`NativeValidator::baseline_plain`]).
    baseline_plain: Mutex<Vec<BaselinePlain>>,
    /// The data facts of the compiled baseline's loads that met no stack stop, whose check met
    /// none, by the module and the solver options of the load and the assumed names, in order
    /// ([`NativeValidator::baseline_data_facts`]).
    baseline_data: Mutex<Vec<BaselineData>>,
    ahead: Mutex<Vec<Ahead>>,
    next_chunk: AtomicU64,
}

/// One entry of [`NativeValidator::baseline_definitions`]: module name, internalized definition,
/// its shared `RunWatchCache`, and optional [`BaselineConfluenceCache`] for incremental mutant
/// loads.
type BaselineDefinition = (
    String,
    Arc<BackendDefinition>,
    Arc<k_rust::whole_text::RunWatchCache>,
    Option<Arc<k_rust::k_rust_backend::confluence::BaselineConfluenceCache>>,
);

/// One entry of [`NativeValidator::baseline_plain`]'s memo: the load's module and solver
/// options, and the plain symbols without a one-value fact.
type BaselinePlain = (String, BackendOptions, Arc<[String]>);

/// One entry of [`NativeValidator::baseline_data_facts`]'s memo: the load's module and solver
/// options, the assumed names in the order given, and the facts.
type BaselineData = (String, BackendOptions, Vec<String>, Arc<DataFacts>);

/// A clone of a memo behind a lock, poisoned or not.
fn cloned<T: Clone>(memo: &Mutex<T>) -> Mutex<T> {
    Mutex::new(memo.lock().unwrap_or_else(PoisonError::into_inner).clone())
}

impl Clone for NativeValidator {
    fn clone(&self) -> Self {
        Self {
            baseline: self.baseline.clone(),
            options: self.options.clone(),
            hooks: self.hooks.clone(),
            compiled_baseline: self.compiled_baseline.clone(),
            baseline_digest: self.baseline_digest.clone(),
            baseline_authors: self.baseline_authors.clone(),
            baseline_support: self.baseline_support.clone(),
            baseline_equations: Mutex::new(
                self.baseline_equations
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .clone(),
            ),
            baseline_representation: self.baseline_representation.clone(),
            baseline_kore: Mutex::new(
                self.baseline_kore
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .clone(),
            ),
            baseline_definitions: cloned(&self.baseline_definitions),
            baseline_loads: cloned(&self.baseline_loads),
            baseline_plain: cloned(&self.baseline_plain),
            baseline_data: cloned(&self.baseline_data),
            ahead: Mutex::new(Vec::new()),
            next_chunk: AtomicU64::new(0),
        }
    }
}

/// A mutant compiled ahead of its turn ([`NativeValidator::compile_ahead`]): its patch, its
/// compiled definition and, for each chunk that asked for it, how many more
/// [`NativeValidator::validate`] calls that chunk counts on taking it.
#[derive(Debug)]
struct Ahead {
    patch: Patch,
    compiled: ValidatedDefinition,
    uses: Vec<(u64, usize)>,
}

impl Ahead {
    fn add_uses(&mut self, chunk: u64, uses: usize) {
        if let Some((_, count)) = self.uses.iter_mut().find(|(owner, _)| *owner == chunk) {
            *count += uses;
        } else {
            self.uses.push((chunk, uses));
        }
    }
}

/// The mutants one [`NativeValidator::compile_ahead`] call keeps, for as long as this value
/// lives. Dropping it drops the uses its call added and every mutant no other chunk still counts
/// on; what other chunks (another caller's, say) keep stays kept.
#[must_use = "dropping the chunk drops its mutants compiled ahead"]
#[derive(Debug)]
pub struct AheadChunk<'v> {
    validator: &'v NativeValidator,
    id: u64,
}

impl Drop for AheadChunk<'_> {
    fn drop(&mut self) {
        self.validator.discard_chunk(self.id);
    }
}

/// How many candidates per compile worker a caller compiles ahead at once
/// ([`NativeValidator::compile_ahead`]; kink-campaign's runner and kink-flow chunk their
/// candidates and mutations by this): enough to keep the workers busy when compile times differ,
/// few enough that what a chunk keeps stays a small multiple of the workers.
pub const AHEAD_PER_WORKER: usize = 4;

/// The most mutants compiled ahead that one worker's share of the memory cap
/// ([`NativeValidator::compile_workers`]) holds: the patch and the claim-withdrawing patch of each
/// of its [`AHEAD_PER_WORKER`] candidates. [`NativeValidator::compile_ahead`] keeps no more than
/// this many per worker, whatever it is given.
pub const KEPT_PER_WORKER: usize = 2 * AHEAD_PER_WORKER;

/// The native stack and heap one compile in flight is estimated to take besides its definition,
/// for the memory cap of [`NativeValidator::compile_workers`].
const COMPILE_BASE_BYTES: u64 = 64 << 20;

/// The bytes one compile in flight is estimated to take per byte of the baseline's
/// `definition.kore`.
const COMPILE_BYTES_PER_KORE_BYTE: u64 = 32;

/// The bytes one mutant compiled ahead and kept is estimated to take besides its definition: its
/// applied mutant while it compiles, then its compiled definition (the relinked definition and
/// its KORE texts).
const KEPT_BASE_BYTES: u64 = 8 << 20;

/// The bytes one kept mutant is estimated to take per byte of the baseline's `definition.kore`.
const KEPT_BYTES_PER_KORE_BYTE: u64 = 8;

impl NativeValidator {
    /// Captures `baseline`; its caller owns prelude policy.
    pub const fn bind(baseline: Baseline, options: CompileOptions) -> Self {
        Self {
            baseline,
            options,
            hooks: None,
            compiled_baseline: OnceLock::new(),
            baseline_digest: OnceLock::new(),
            baseline_authors: OnceLock::new(),
            baseline_support: OnceLock::new(),
            baseline_equations: Mutex::new(None),
            baseline_representation: OnceLock::new(),
            baseline_kore: Mutex::new(None),
            baseline_definitions: Mutex::new(Vec::new()),
            baseline_loads: Mutex::new(Vec::new()),
            baseline_plain: Mutex::new(Vec::new()),
            baseline_data: Mutex::new(Vec::new()),
            ahead: Mutex::new(Vec::new()),
            next_chunk: AtomicU64::new(0),
        }
    }

    /// [`Self::bind`] for a definition whose hooks `hooks` serve beside the default table
    /// (`None`: exactly [`Self::bind`]). Every side it compiles, the baseline and each mutant, is
    /// compiled with `options` admitting the modules' namespaces ([`HookModules::compile_options`])
    /// and carries the modules ([`ValidatedDefinition::hook_modules`]), so each backend built for
    /// it evaluates their hooks ([`ValidatedDefinition::backend`]).
    ///
    /// # Errors
    ///
    /// `options` lowers for another backend than k-rust's, which has no hook table.
    pub fn bind_with_hook_modules(
        baseline: Baseline,
        options: CompileOptions,
        hooks: Option<HookModules>,
    ) -> Result<Self, String> {
        let Some(hooks) = hooks else {
            return Ok(Self::bind(baseline, options));
        };
        let options = hooks.compile_options(options)?;
        let mut validator = Self::bind(baseline, options);
        validator.hooks = Some(hooks);
        Ok(validator)
    }

    /// The hook modules this validator's sides carry; `None` for the default table.
    pub const fn hook_modules(&self) -> Option<&HookModules> {
        self.hooks.as_ref()
    }

    pub const fn baseline(&self) -> &Baseline {
        &self.baseline
    }

    /// Seed the in-memory baseline compile memo from persisted [`CompiledKoreArtifacts`]
    /// loaded by a caller's cache, skipping [`Self::compile_baseline_uncached`].
    ///
    /// Returns `true` if the memo was seeded (had not yet been compiled or seeded).
    pub fn seed_compiled_baseline(&self, artifacts: CompiledKoreArtifacts) -> bool {
        let loaded = self.baseline.loaded();
        let validated = ValidatedDefinition {
            definition: loaded.definition().clone(),
            artifacts,
            options: self.options.clone(),
            hooks: self.hooks.clone(),
            origins: None,
            parsed_kore: KoreCache::default(),
            normalized_kore: KoreCache::default(),
        };
        self.compiled_baseline.set(Ok(Arc::new(validated))).is_ok()
    }

    /// Compiles the unpatched baseline, once per validator.
    ///
    /// The first call compiles; every later call, on this validator or on a clone made
    /// after it, returns a clone of that result, success or failure. The memo has no key
    /// of its own because the validator is the key: its baseline and compile options are
    /// fixed at [`NativeValidator::bind`] and never change. Returning the memo instead of
    /// compiling again rests on k-rust compile determinism (the same loaded definition
    /// under the same options compiles to the same artifacts), a premise replay already
    /// takes. Mutant compiles ([`NativeValidator::validate`]) are never memoised, but a
    /// caller may compile some ahead ([`NativeValidator::compile_ahead`]).
    pub fn compile_baseline(&self) -> Result<ValidatedDefinition, NativeFailure> {
        self.compiled()
            .as_ref()
            .map(|compiled| ValidatedDefinition::clone(compiled))
            .map_err(Clone::clone)
    }

    /// [`Self::compile_baseline`]'s result, shared: the memo itself behind an [`Arc`], not a
    /// copy of it, for a caller that only reads it (every campaign call reads it once or more).
    /// The same value [`Self::compile_baseline`] returns a copy of.
    ///
    /// # Errors
    ///
    /// [`Self::compile_baseline`]'s.
    pub fn shared_baseline(&self) -> Result<Arc<ValidatedDefinition>, NativeFailure> {
        self.compiled().clone()
    }

    /// The memo of [`Self::compile_baseline`], compiled on first use.
    fn compiled(&self) -> &Result<Arc<ValidatedDefinition>, NativeFailure> {
        self.compiled_baseline
            .get_or_init(|| self.compile_baseline_uncached().map(Arc::new))
    }

    /// The compiled baseline's [`ValidatedDefinition::kore_sha256`], computed once per validator
    /// and shared by every caller after, on any thread and by a clone made after. It is a function
    /// of the compiled baseline's four KORE texts alone, which the validator fixes
    /// ([`Self::compile_baseline`]), so the memo needs no key of its own; the digest is computed
    /// only once the compile succeeded, which the validator keeps.
    ///
    /// # Errors
    ///
    /// [`Self::compile_baseline`]'s.
    pub fn baseline_kore_sha256(&self) -> Result<Sha256Digest, NativeFailure> {
        let compiled = self.compiled().as_ref().map_err(Clone::clone)?;
        Ok(*self.baseline_digest.get_or_init(|| compiled.kore_sha256()))
    }

    /// The compiled baseline's rule authors ([`RuleAuthors::of`] of [`Self::compile_baseline`]'s
    /// side), read once per validator and shared by every caller after, on any thread and by a
    /// clone made after. They read only the side's source definition, its compiled sentence
    /// provenance and its origins (none, for the baseline), which the validator fixes, so the
    /// memo needs no key of its own; they are read only once the compile succeeded.
    ///
    /// # Errors
    ///
    /// [`Self::compile_baseline`]'s.
    pub fn baseline_rule_authors(&self) -> Result<Arc<RuleAuthors>, NativeFailure> {
        let compiled = self.compiled().as_ref().map_err(Clone::clone)?;
        Ok(Arc::clone(
            self.baseline_authors
                .get_or_init(|| Arc::new(RuleAuthors::of(compiled))),
        ))
    }

    /// The baseline's claim support ([`ClaimSupport::new`] of [`Self::baseline`]), read once per
    /// validator and shared by every caller after, on any thread and by a clone made after. It
    /// reads only the baseline's loaded definition, which [`Self::bind`] fixes, so the memo needs
    /// no key of its own; the read cannot fail.
    pub fn baseline_claim_support(&self) -> Arc<ClaimSupport> {
        Arc::clone(
            self.baseline_support
                .get_or_init(|| Arc::new(ClaimSupport::new(&self.baseline))),
        )
    }

    /// The equations of the compiled baseline ([`CompiledEquations::of`] of
    /// [`Self::compile_baseline`]'s side), read once per validator and shared by every caller
    /// after, on any thread. They are a function of the side's KORE texts alone (k-rust
    /// internalizes the same text to the same definition), and the side is fixed by the
    /// validator ([`Self::compile_baseline`]), so the memo needs no key of its own. Only a read
    /// that succeeded is kept: a failure (a baseline that does not compile, or whose KORE does
    /// not internalize again) need not be a fact of the definition (a stack stop on the asking
    /// thread, say), so the next caller reads again.
    ///
    /// # Errors
    ///
    /// The baseline does not compile, or [`CompiledEquations::of`]'s refusal.
    pub fn baseline_equations(&self) -> Result<Arc<CompiledEquations>, String> {
        let mut memo = self
            .baseline_equations
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(equations) = memo.as_ref() {
            return Ok(Arc::clone(equations));
        }
        let compiled = self.compiled().as_ref().map_err(ToString::to_string)?;
        let equations = Arc::new(CompiledEquations::of(compiled)?);
        *memo = Some(Arc::clone(&equations));
        Ok(equations)
    }

    /// The representation check of the compiled baseline ([`validate_representation`] of
    /// [`Self::compile_baseline`]'s side), passed once per validator: a pass is a function of the
    /// side's KORE texts and loaded definition, which the validator fixes, so it is kept and
    /// every later call passes without checking again. A refusal is not kept (as
    /// [`Self::baseline_equations`]'s failure is not), so every call that meets one checks
    /// again. `None` where the baseline does not compile, which has no side to check.
    pub fn baseline_representation(&self) -> Option<Result<(), RepresentationError>> {
        if self.baseline_representation.get().is_some() {
            return Some(Ok(()));
        }
        let compiled = self.compiled().as_ref().ok()?;
        let checked = validate_representation(compiled);
        if checked.is_ok() {
            let _ = self.baseline_representation.set(());
        }
        Some(checked)
    }

    /// The reads of the compiled baseline's KORE text ([`KoreReads::of`] of
    /// [`Self::compile_baseline`]'s `definition_kore`), made once per validator and shared by
    /// every caller after, on any thread. Each is a function of that text alone (the parse, and
    /// scans of the parsed declarations), and the text is fixed by the validator
    /// ([`Self::compile_baseline`]), so the memo needs no key of its own. Only reads that
    /// succeeded are kept: a parse that failed (a baseline that does not compile, or a refusal
    /// on the asking thread) is made again by the next caller, on its own thread, as every
    /// caller made it before the memo. The first caller reads while the others wait.
    ///
    /// # Errors
    ///
    /// The baseline does not compile, or its KORE does not parse.
    pub fn baseline_kore(&self) -> Result<Arc<KoreReads>, String> {
        let mut memo = self
            .baseline_kore
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(kore) = memo.as_ref() {
            return Ok(Arc::clone(kore));
        }
        let compiled = self.compiled().as_ref().map_err(ToString::to_string)?;
        let parsed = compiled
            .parsed_definition()
            .map_err(|error| error.to_string())?;
        let kore = Arc::new(KoreReads::of_shared(parsed));
        *memo = Some(Arc::clone(&kore));
        Ok(kore)
    }

    /// The internalized baseline definition for `module` and its shared `RunWatchCache`,
    /// loaded once per validator in `CheckScope::All` (so subsequent `DataFacts::of` calls hit
    /// `all_value_claims` directly) and reused by every later caller when the load met no stack
    /// stop.
    ///
    /// # Errors
    ///
    /// The baseline does not compile, its KORE does not parse, it holds an unread set-aside
    /// axiom, or the backend refuses to internalize `module`.
    pub fn baseline_definition(
        &self,
        module: &str,
    ) -> Result<(Arc<BackendDefinition>, Arc<k_rust::whole_text::RunWatchCache>), String> {
        let mut memo = self
            .baseline_definitions
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some((_, selected, watches, _)) = memo
            .iter()
            .find(|(read_module, _, _, _)| read_module == module)
        {
            return Ok((Arc::clone(selected), Arc::clone(watches)));
        }
        let compiled = self.compiled().as_ref().map_err(ToString::to_string)?;
        let kore = self.baseline_kore()?;
        Backend::refuse_unread_set_aside(&kore.parsed, module)
            .map_err(|error| error.to_string())?;
        let hooks = compiled.hook_table();
        let (selected, confluence_cache) =
            BackendDefinition::internalize_with_hook_table_and_cache(&kore.parsed, module, hooks)
                .map_err(|error| error.to_string())?;
        let selected = Arc::new(selected);
        let watches = Arc::new(k_rust::whole_text::RunWatchCache::new());
        if DefinitionExclusions::load_stack_stops(&selected) == 0 {
            memo.push((
                module.to_owned(),
                Arc::clone(&selected),
                Arc::clone(&watches),
                confluence_cache,
            ));
        }
        Ok((selected, watches))
    }

    /// The baseline's incremental confluence cache for `module`, if [`Self::baseline_definition`]
    /// produced one (zero stack stops, zero witness proposals, zero load-record facts).
    #[must_use]
    pub fn baseline_confluence_cache(
        &self,
        module: &str,
    ) -> Option<Arc<k_rust::k_rust_backend::confluence::BaselineConfluenceCache>> {
        let memo = self
            .baseline_definitions
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        memo.iter()
            .find(|(read_module, _, _, _)| read_module == module)
            .and_then(|(_, _, _, cache)| cache.clone())
    }

    /// The reads of a load of the compiled baseline ([`LoadReads::of`]) whose selected
    /// definition is `selected`: the definition the backend built from the compiled baseline's
    /// KORE ([`ValidatedDefinition::backend`], so with the validator's hook table) for `module`
    /// under `solver` selected for the default module.
    ///
    /// Where that load met no stack stop ([`DefinitionExclusions::load_stack_stops`] of
    /// `selected` is zero), the loaded definition is a function of the KORE text, `module` and
    /// `solver` alone, and so are the reads, which read only it, the parsed text
    /// ([`Self::baseline_kore`]) and the compiled baseline's execution definition and compile
    /// options, fixed by the validator. They are then made once per `module` and `solver` and
    /// shared by every caller after: every load with no stack stop has the definition the first
    /// one read. A load that met a stack stop has a definition of its own thread: its reads are
    /// made from it and neither kept nor taken from the memo.
    ///
    /// # Errors
    ///
    /// [`Self::baseline_kore`]'s.
    pub fn baseline_load_reads(
        &self,
        module: &str,
        solver: BackendOptions,
        selected: &BackendDefinition,
    ) -> Result<Arc<LoadReads>, String> {
        let read = || -> Result<LoadReads, String> {
            let kore = self.baseline_kore()?;
            let compiled = self.compiled().as_ref().map_err(ToString::to_string)?;
            Ok(LoadReads::of(compiled, &kore.parsed, selected))
        };
        if DefinitionExclusions::load_stack_stops(selected) != 0 {
            return read().map(Arc::new);
        }
        let mut memo = self
            .baseline_loads
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some((_, _, reads)) = memo
            .iter()
            .find(|(read_module, read_solver, _)| read_module == module && *read_solver == solver)
        {
            return Ok(Arc::clone(reads));
        }
        let reads = Arc::new(read()?);
        memo.push((module.to_owned(), solver, Arc::clone(&reads)));
        Ok(reads)
    }

    /// The plain symbols without a one-value fact ([`crate::plain::plain_without_one_value`]) of
    /// a load of the compiled baseline whose selected definition is `selected`, as
    /// [`Self::baseline_load_reads`] reads that load: the read reads only `selected`'s symbols
    /// and their attributes, so where the load met no stack stop it is a function of the KORE
    /// text, `module` and `solver` alone, made once per `module` and `solver` and shared by
    /// every caller after. A load that met a stack stop reads its own, neither kept nor taken
    /// from the memo. The read cannot fail.
    pub fn baseline_plain(
        &self,
        module: &str,
        solver: BackendOptions,
        selected: &BackendDefinition,
    ) -> Arc<[String]> {
        let read = || Arc::from(crate::plain::plain_without_one_value(selected));
        if DefinitionExclusions::load_stack_stops(selected) != 0 {
            return read();
        }
        let mut memo = self
            .baseline_plain
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some((_, _, plain)) = memo
            .iter()
            .find(|(read_module, read_solver, _)| read_module == module && *read_solver == solver)
        {
            return Arc::clone(plain);
        }
        let plain: Arc<[String]> = read();
        memo.push((module.to_owned(), solver, Arc::clone(&plain)));
        plain
    }

    /// The data facts ([`DataFacts::of`]) of a load of the compiled baseline whose selected
    /// definition is `selected`, as [`Self::baseline_load_reads`] reads that load, reading the
    /// findings `assume_joined` names as assumed.
    ///
    /// The facts read only `selected` and `assume_joined` (the full critical-pair check of the
    /// definition, the names applied in their order, and the definition's function theory). Where
    /// the load met no stack stop, `selected` is a function of the KORE text, `module` and
    /// `solver` alone; where the check met none either ([`DataFacts::stack_stopped`]), the facts
    /// are a function of those and `assume_joined`, the same on every thread. Only such facts are
    /// kept, once per `module`, `solver` and `assume_joined` (in order: the refusals follow it),
    /// and taken by every later caller whose load met no stack stop. Facts whose check met a stop
    /// depend on their thread: they are returned and not kept, so the next caller checks again.
    ///
    /// A caller whose load met a stack stop checks its own load, neither kept nor taken. A caller
    /// whose load met none takes the kept facts without checking: it cannot know whether its own
    /// check would have met a stop without making it, and the kept facts are what a check that
    /// meets none gives on any thread (the session's facts are taken the same way across calls
    /// and by a fork on another thread, kink-campaign `BaselineSession`).
    pub fn baseline_data_facts(
        &self,
        module: &str,
        solver: BackendOptions,
        selected: &BackendDefinition,
        assume_joined: &[String],
    ) -> Arc<DataFacts> {
        if DefinitionExclusions::load_stack_stops(selected) != 0 {
            return Arc::new(DataFacts::of(selected, assume_joined));
        }
        let cache = self.baseline_confluence_cache(module);
        let read = || Arc::new(DataFacts::of_seeding_cache(selected, assume_joined, cache.as_deref()));
        let mut memo = self
            .baseline_data
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some((_, _, _, facts)) = memo.iter().find(|(read_module, read_solver, names, _)| {
            read_module == module && *read_solver == solver && names == assume_joined
        }) {
            return Arc::clone(facts);
        }
        let facts = read();
        if !facts.stack_stopped() {
            memo.push((
                module.to_owned(),
                solver,
                assume_joined.to_vec(),
                Arc::clone(&facts),
            ));
        }
        facts
    }

    /// [`DefinitionExclusions::load_validated`] of the compiled baseline: a load of its own (the
    /// backend is built here, from a copy of [`Self::baseline_kore`]'s parse rather than a parse
    /// of its own), with the exclusions [`Self::baseline_load_reads`] gives for it, which are the
    /// load's own where it met a stack stop. Every part is what
    /// [`DefinitionExclusions::load_validated`] of [`Self::compile_baseline`]'s side gives: the
    /// parse is a function of the text, and the exclusions are [`DefinitionExclusions::of`] of
    /// the same parse, load and builtin source prefixes.
    ///
    /// # Errors
    ///
    /// The baseline does not compile, its KORE does not parse, or the backend refuses to load it.
    pub fn baseline_validated_load(
        &self,
        module: &str,
        solver: BackendOptions,
    ) -> Result<crate::exclusion::ValidatedLoad, String> {
        let compiled = self.compiled().as_ref().map_err(ToString::to_string)?;
        let kore = self.baseline_kore()?;
        let (selected, watches) = self.baseline_definition(module)?;
        let backend = compiled
            .backend_prepared(
                Arc::clone(&kore.parsed),
                Arc::clone(&selected),
                watches,
                solver,
            )
            .map_err(|error| error.to_string())?;
        let exclusions = self
            .baseline_load_reads(module, solver, &selected)?
            .exclusions
            .clone();
        Ok(crate::exclusion::ValidatedLoad {
            exclusions,
            backend,
            kore: (*kore.parsed).clone(),
        })
    }

    /// How many threads [`NativeValidator::compile_ahead`] uses when `requested` are asked
    /// for: at most `requested`, the host's available parallelism, and the memory cap, and at
    /// least 1.
    ///
    /// The memory cap gives compiling ahead half of the process's allowance (k-rust's
    /// `Allowance::of_process`: the smallest of the cgroup's `memory.max`, `RLIMIT_AS` or
    /// `RLIMIT_DATA` and physical memory), and counts for each worker what its share of a chunk
    /// holds at once: one compile in flight, at an estimated 64 MiB plus 32 bytes per byte of the
    /// baseline's `definition.kore`, and the [`KEPT_PER_WORKER`] mutants compiled ahead that
    /// [`NativeValidator::compile_ahead`] keeps at most per worker, at an estimated 8 MiB plus 8
    /// bytes per byte each (the applied mutant while it compiles, then the compiled definition
    /// until its turn). The compile estimate is about twice what one more worker was measured to
    /// take (re-pin L1-3: 12 MiB plus about 25 bytes per byte, 31 MiB on `examples/imp`) and
    /// matches k-rust's 0.55-1.5 GiB per KEVM compile; the kept estimate is two to three times
    /// what a kept mutant was measured to take (re-pin L1-3-fix-1: 4.4 to 5.7 MiB, about 4 MiB
    /// plus 2.4 bytes per byte, on `examples/imp` and three flow fixtures; not measured on a large
    /// definition). k-rust promises no wall time or peak memory under concurrency, so the cap
    /// bounds memory; it never changes a result. A baseline that does not compile gets 1.
    pub fn compile_workers(&self, requested: usize) -> usize {
        if requested <= 1 {
            return 1;
        }
        let Ok(baseline) = self.compiled() else {
            return 1;
        };
        let kore = u64::try_from(baseline.artifacts.definition_kore.len()).unwrap_or(u64::MAX);
        let per_compile = COMPILE_BYTES_PER_KORE_BYTE
            .saturating_mul(kore)
            .saturating_add(COMPILE_BASE_BYTES);
        let per_kept = KEPT_BYTES_PER_KORE_BYTE
            .saturating_mul(kore)
            .saturating_add(KEPT_BASE_BYTES);
        let per_worker = per_kept
            .saturating_mul(KEPT_PER_WORKER as u64)
            .saturating_add(per_compile);
        let allowance = k_rust::k_rust_backend::allowance::Allowance::of_process().bytes();
        let cap = usize::try_from(allowance / 2 / per_worker).unwrap_or(usize::MAX);
        let threads = std::thread::available_parallelism().map_or(1, NonZeroUsize::get);
        requested.min(threads).min(cap).max(1)
    }

    /// Compiles `patches` ahead of their [`NativeValidator::validate`] calls on up to
    /// [`compile_workers(workers)`](NativeValidator::compile_workers) threads, joins them all,
    /// and keeps each mutant that compiles for the `validate` calls of an equal patch (one per
    /// time the patch is given; a patch already kept gains those calls without compiling again)
    /// until they take it or the returned chunk is dropped.
    ///
    /// Each patch is applied on the calling thread, in the order given; a worker thread only
    /// relinks and compiles an applied mutant (see the module documentation). With one worker it
    /// does nothing: every mutant then compiles in its `validate` call, as without compiling
    /// ahead. A patch that is refused (by kink-patch, at relinking or by the compiler) is not
    /// kept, and neither is one whose application or compile panics: its `validate` call applies
    /// and compiles it again on the calling thread, which then gives today's refusal (or panic)
    /// at today's point. What is kept equals what `validate` would compile on the calling thread,
    /// so compiling ahead changes no artifact, status or report; the premise is the one
    /// [`NativeValidator::compile_baseline`] and replay take.
    ///
    /// At most [`KEPT_PER_WORKER`] times the workers' count of mutants are kept at once, counting
    /// those other chunks still keep: the patches past that are not compiled ahead, and compile
    /// in their `validate` call. That is what the memory cap of `compile_workers` counts.
    pub fn compile_ahead(&self, patches: &[Patch], workers: usize) -> AheadChunk<'_> {
        let workers = self.compile_workers(workers);
        self.compile_ahead_on(patches, workers, workers.saturating_mul(KEPT_PER_WORKER))
    }

    /// [`NativeValidator::compile_ahead`] with exactly `workers` threads (at most one per patch)
    /// keeping at most `kept` mutants at once.
    fn compile_ahead_on(&self, patches: &[Patch], workers: usize, kept: usize) -> AheadChunk<'_> {
        let chunk = AheadChunk {
            validator: self,
            id: self.next_chunk.fetch_add(1, Ordering::Relaxed),
        };
        if workers <= 1 {
            return chunk;
        }
        let mut distinct: Vec<(&Patch, usize)> = Vec::new();
        {
            let mut held = self.ahead.lock().unwrap_or_else(PoisonError::into_inner);
            for patch in patches {
                if let Some(kept) = held.iter_mut().find(|kept| kept.patch == *patch) {
                    kept.add_uses(chunk.id, 1);
                } else if let Some((_, uses)) = distinct.iter_mut().find(|(p, _)| *p == patch) {
                    *uses += 1;
                } else {
                    distinct.push((patch, 1));
                }
            }
            distinct.truncate(kept.saturating_sub(held.len()));
        }
        // Applying types each edited rule through a recursion with no stack guard: it stays on
        // the calling thread, in the order given.
        let applied = distinct
            .iter()
            .map(|(patch, _)| {
                catch_unwind(AssertUnwindSafe(|| apply(&self.baseline, patch)))
                    .ok()
                    .and_then(Result::ok)
            })
            .collect::<Vec<Option<Mutant>>>();
        let jobs = applied
            .iter()
            .enumerate()
            .filter_map(|(index, mutant)| mutant.as_ref().map(|mutant| (index, mutant)))
            .collect::<Vec<_>>();
        let compiled = distinct
            .iter()
            .map(|_| OnceLock::new())
            .collect::<Vec<OnceLock<ValidatedDefinition>>>();
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..workers.min(jobs.len()) {
                scope.spawn(|| {
                    loop {
                        let job = next.fetch_add(1, Ordering::Relaxed);
                        let Some(&(index, mutant)) = jobs.get(job) else {
                            break;
                        };
                        if let Ok(Ok(side)) =
                            catch_unwind(AssertUnwindSafe(|| self.compile_mutant(mutant)))
                        {
                            let _ = compiled[index].set(side);
                        }
                    }
                });
            }
        });
        drop(applied);
        let mut held = self.ahead.lock().unwrap_or_else(PoisonError::into_inner);
        for ((patch, uses), side) in distinct.into_iter().zip(compiled) {
            if let Some(compiled) = side.into_inner() {
                held.push(Ahead {
                    patch: patch.clone(),
                    compiled,
                    uses: vec![(chunk.id, uses)],
                });
            }
        }
        chunk
    }

    /// Drops the uses chunk `id` added, and every kept mutant no chunk counts on any more.
    fn discard_chunk(&self, id: u64) {
        let mut held = self.ahead.lock().unwrap_or_else(PoisonError::into_inner);
        held.retain_mut(|kept| {
            kept.uses.retain(|(owner, _)| *owner != id);
            !kept.uses.is_empty()
        });
    }

    /// The mutant of an equal patch compiled ahead, if one is kept, counting this use against
    /// the earliest chunk that still counts on one.
    fn take_ahead(&self, patch: &Patch) -> Option<ValidatedDefinition> {
        let mut held = self.ahead.lock().unwrap_or_else(PoisonError::into_inner);
        let at = held.iter().position(|kept| kept.patch == *patch)?;
        let uses = &mut held[at].uses;
        uses[0].1 -= 1;
        if uses[0].1 == 0 {
            uses.remove(0);
        }
        Some(if uses.is_empty() {
            held.remove(at).compiled
        } else {
            held[at].compiled.clone()
        })
    }

    fn compile_baseline_uncached(&self) -> Result<ValidatedDefinition, NativeFailure> {
        let loaded = self.baseline.loaded();
        let artifacts =
            self.compile_loaded(loaded)
                .map_err(|error| NativeFailure::Compilation {
                    stage: error.stage,
                    detail: error
                        .diagnostics
                        .iter()
                        .fold(error.message, |detail, diagnostic| {
                            format!("{detail}; {}", diagnostic.message)
                        }),
                })?;
        Ok(ValidatedDefinition {
            definition: loaded.definition().clone(),
            artifacts,
            options: self.options.clone(),
            hooks: self.hooks.clone(),
            origins: None,
            parsed_kore: KoreCache::default(),
            normalized_kore: KoreCache::default(),
        })
    }

    /// Applies `patch` to the baseline and compiles the mutant.
    ///
    /// Nothing escapes on failure: a rejection holds only diagnostics, and a
    /// patched definition is published only inside a [`ValidatedDefinition`].
    ///
    /// A mutant of an equal patch compiled ahead ([`NativeValidator::compile_ahead`]) is
    /// returned instead of compiling again; it is the same definition.
    pub fn validate(&self, patch: &Patch) -> Result<ValidatedDefinition, MutantRejection> {
        if let Some(side) = self.take_ahead(patch) {
            return Ok(side);
        }
        self.compile(patch)
    }

    /// Applies `patch` to the baseline, relinks and compiles the mutant, on this thread.
    fn compile(&self, patch: &Patch) -> Result<ValidatedDefinition, MutantRejection> {
        let mutant = apply(&self.baseline, patch).map_err(MutantRejection::Patch)?;
        self.compile_mutant(&mutant)
    }

    /// Relinks and compiles an applied mutant: the two steps a compile-ahead worker runs.
    fn compile_mutant(&self, mutant: &Mutant) -> Result<ValidatedDefinition, MutantRejection> {
        let loaded = mutant
            .to_loaded(&self.baseline)
            .map_err(MutantRejection::Relink)?;
        let artifacts = self
            .compile_loaded(&loaded)
            .map_err(MutantRejection::Compilation)?;
        Ok(ValidatedDefinition {
            definition: loaded.into_definition(),
            artifacts,
            options: self.options.clone(),
            hooks: self.hooks.clone(),
            origins: Some(mutant.origins().clone()),
            parsed_kore: KoreCache::default(),
            normalized_kore: KoreCache::default(),
        })
    }

    fn compile_loaded(
        &self,
        loaded: &LoadedDefinition,
    ) -> Result<CompiledKoreArtifacts, CompileError> {
        compile_loaded_definition(loaded, self.options.clone())
    }
}

/// Why a patch did not yield a compiled mutant. It carries no definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MutantRejection {
    /// kink-patch rejected the patch; nothing was compiled.
    Patch(PatchFailure),
    /// k-rust rejected the patched definition; the error holds its stage
    /// and diagnostics only.
    Compilation(CompileError),
    /// k-rust refused to rebuild the patched definition at the loaded
    /// stage (`LoadedDefinition::with_definition`); nothing was compiled.
    Relink(LoadError),
}

impl fmt::Display for MutantRejection {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Patch(failure) => write!(formatter, "patch rejected: {failure}"),
            Self::Compilation(error) => error.fmt(formatter),
            Self::Relink(error) => write!(formatter, "relink rejected: {error}"),
        }
    }
}

impl std::error::Error for MutantRejection {}

/// The reads every runtime of a compiled side makes of its KORE text alone
/// (`artifacts().definition_kore`): the text parsed, its symbols' sorts and its defined functions.
/// [`NativeValidator::baseline_kore`] keeps the compiled baseline's.
#[derive(Debug)]
pub struct KoreReads {
    /// The text, parsed and shared behind an [`Arc`].
    pub parsed: Arc<KoreDefinition>,
    /// Every non-parametric symbol declaration's sorts ([`SymbolSorts::from_definition`]).
    pub symbol_sorts: SymbolSorts,
    /// The KORE symbols declared `function` without a hook: the symbols equations define. Shared:
    /// every runtime of the side reads it ([`crate::coverage`]'s leaf census) and none changes it.
    pub functions: Arc<BTreeSet<String>>,
}

impl KoreReads {
    /// The reads of `parsed`, a side's compiled KORE.
    #[must_use]
    pub fn of(parsed: KoreDefinition) -> Self {
        Self::of_shared(Arc::new(parsed))
    }

    /// The reads of a shared already-parsed KORE definition.
    #[must_use]
    pub fn of_shared(parsed: Arc<KoreDefinition>) -> Self {
        let functions = parsed
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
            .filter_map(|sentence| match sentence {
                k_rust::kore::ast::Sentence::SymbolDeclaration {
                    hooked,
                    symbol,
                    attributes,
                    ..
                } if !hooked
                    && attributes.has(k_rust::names::KoreAttribute::Function)
                    && !attributes.has(k_rust::names::KoreAttribute::Hook) =>
                {
                    Some(symbol.name.clone())
                }
                _ => None,
            })
            .collect();
        Self {
            symbol_sorts: SymbolSorts::from_definition(&parsed),
            functions: Arc::new(functions),
            parsed,
        }
    }
}

/// The reads every runtime of a compiled side makes of one load of it: what the definition
/// contributes to its runs' exclusions ([`DefinitionExclusions::of`]) and its context freezers
/// ([`Freezers::of`]). [`NativeValidator::baseline_load_reads`] keeps the compiled baseline's.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoadReads {
    pub exclusions: DefinitionExclusions,
    pub freezers: Freezers,
}

impl LoadReads {
    /// The reads of `side`'s load whose selected definition is `selected` (the definition its
    /// backend selected for the default module), `kore` being `side`'s compiled KORE, parsed.
    #[must_use]
    pub fn of(
        side: &ValidatedDefinition,
        kore: &KoreDefinition,
        selected: &BackendDefinition,
    ) -> Self {
        Self {
            exclusions: DefinitionExclusions::of(
                kore,
                selected,
                &side.options.builtin_source_prefixes,
            ),
            freezers: Freezers::of(&side.artifacts.execution_definition, selected),
        }
    }
}

/// Lazy per-artifact KORE parse/normalization cache shared across clones and ignored by `Eq`.
#[derive(Default)]
struct KoreCache(OnceLock<Result<Arc<KoreDefinition>, k_rust::kore::parser::ParseError>>);

impl Clone for KoreCache {
    fn clone(&self) -> Self {
        let cell = OnceLock::new();
        if let Some(value) = self.0.get() {
            let _ = cell.set(value.clone());
        }
        Self(cell)
    }
}

impl fmt::Debug for KoreCache {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("KoreCache")
            .field(&self.0.get().is_some())
            .finish()
    }
}

/// A compiled baseline or mutant. It is only built after compilation succeeded.
#[derive(Clone, Debug)]
pub struct ValidatedDefinition {
    definition: Definition,
    artifacts: CompiledKoreArtifacts,
    options: CompileOptions,
    /// The hook modules it was compiled for, which every load of it evaluates with.
    hooks: Option<HookModules>,
    origins: Option<BTreeMap<SentenceRef, SentenceOrigin>>,
    parsed_kore: KoreCache,
    normalized_kore: KoreCache,
}

impl PartialEq for ValidatedDefinition {
    fn eq(&self, other: &Self) -> bool {
        self.definition == other.definition
            && self.artifacts == other.artifacts
            && self.options == other.options
            && self.hooks == other.hooks
            && self.origins == other.origins
    }
}

impl Eq for ValidatedDefinition {}

impl ValidatedDefinition {
    /// Execution-relevant identity of the four compiled KORE fields.
    pub fn kore_sha256(&self) -> kink_patch::Sha256Digest {
        let value = serde_json::json!({
            "definition": self.artifacts.definition_kore,
            "macros": self.artifacts.macros_kore,
            "rewrite_order": self.artifacts.execution_rewrite_order,
            "syntax": self.artifacts.syntax_definition_kore,
        });
        kink_patch::payload_digest(
            kink_patch::COMPILED_KORE_DOMAIN,
            kink_patch::canonical_json(&value).as_bytes(),
        )
    }

    /// The loaded source definition that was compiled.
    pub const fn definition(&self) -> &Definition {
        &self.definition
    }

    pub const fn artifacts(&self) -> &CompiledKoreArtifacts {
        &self.artifacts
    }

    /// Exact backend, KORE width, claims mode, and hook namespace profile used for lowering.
    pub const fn compile_options(&self) -> &CompileOptions {
        &self.options
    }

    /// For a mutant, where each of its sentences came from; `None` for the baseline.
    pub const fn origins(&self) -> Option<&BTreeMap<SentenceRef, SentenceOrigin>> {
        self.origins.as_ref()
    }

    /// The hook modules it was compiled for ([`NativeValidator::bind_with_hook_modules`]);
    /// `None` when its hooks are the default table's.
    pub const fn hook_modules(&self) -> Option<&HookModules> {
        self.hooks.as_ref()
    }

    /// The hook table this side's loads evaluate with.
    #[must_use]
    pub fn hook_table(&self) -> k_rust_hooks::HookTable {
        match &self.hooks {
            None => k_rust::k_rust_backend::hook_table::default_table(),
            Some(hooks) => hooks.table().clone(),
        }
    }

    /// Parses `artifacts().definition_kore` once and shares the parsed AST across callers.
    ///
    /// # Errors
    ///
    /// When `definition_kore` does not parse as KORE.
    pub fn parsed_definition(
        &self,
    ) -> Result<Arc<KoreDefinition>, k_rust::kore::parser::ParseError> {
        self.parsed_kore
            .0
            .get_or_init(|| {
                k_rust::kore::parser::parse_definition(&self.artifacts.definition_kore)
                    .map(Arc::new)
            })
            .clone()
    }

    /// Normalizes `definition_kore` for [`crate::equivalent_compilation`] once and shares the
    /// normalized AST across comparisons.
    ///
    /// # Errors
    ///
    /// When `definition_kore` does not parse as KORE.
    pub(crate) fn normalized_definition(
        &self,
    ) -> Result<Arc<KoreDefinition>, k_rust::kore::parser::ParseError> {
        self.normalized_kore
            .0
            .get_or_init(|| {
                self.parsed_definition()
                    .map(|parsed| Arc::new(crate::equivalence::normalize_definition(&parsed)))
            })
            .clone()
    }

    /// [`Self::backend`], sharing an already-parsed [`Arc`] KORE definition and running the load's
    /// critical-pair check in `check_scope`.
    ///
    /// # Errors
    ///
    /// Refusal of an unread set-aside axiom, or backend refusal to load `parsed`.
    pub fn backend_shared(
        &self,
        parsed: Arc<KoreDefinition>,
        module: impl Into<String>,
        check_scope: k_rust::k_rust_backend::confluence::CheckScope,
        options: BackendOptions,
    ) -> Result<Backend, BackendError> {
        let module = module.into();
        Backend::refuse_unread_set_aside(&parsed, &module)?;
        Backend::from_shared_definition_with_scope(
            parsed,
            module,
            self.hook_table(),
            check_scope,
            options,
        )
    }

    /// [`Self::backend_shared`] in `CheckScope::All`, accelerating the load's critical-pair check
    /// incrementally against `baseline_cache` when provided.
    ///
    /// # Errors
    ///
    /// Refusal of an unread set-aside axiom, or backend refusal to load `parsed`.
    pub fn backend_shared_against_baseline(
        &self,
        parsed: Arc<KoreDefinition>,
        module: impl Into<String>,
        baseline_cache: Option<Arc<k_rust::k_rust_backend::confluence::BaselineConfluenceCache>>,
        options: BackendOptions,
    ) -> Result<Backend, BackendError> {
        let module = module.into();
        Backend::refuse_unread_set_aside(&parsed, &module)?;
        Backend::from_shared_definition_with_baseline(
            parsed,
            module,
            self.hook_table(),
            baseline_cache,
            options,
        )
    }

    /// Builds a fresh per-thread [`Backend`] seeded with an already-internalized `selected`
    /// definition and shared `run_watches` cache, retaining `checks_runs() == true`.
    ///
    /// # Errors
    ///
    /// Backend solver initialization error.
    pub fn backend_prepared(
        &self,
        parsed: Arc<KoreDefinition>,
        selected: Arc<BackendDefinition>,
        run_watches: Arc<k_rust::whole_text::RunWatchCache>,
        options: BackendOptions,
    ) -> Result<Backend, BackendError> {
        Backend::from_prepared_shared(parsed, selected, run_watches, options)
    }

    /// The backend of `parsed`, this side's compiled KORE (`artifacts().definition_kore`), for
    /// the module `module`, under `options`: kink's route (`Backend::from_definition`), whose
    /// every definition is evaluated with the side's table, the default table followed by its
    /// hook modules' providers when it has any. Every backend kink builds for a side is built
    /// here, so none evaluates a side compiled for modules without them.
    ///
    /// kink's route answers without reading the text, so before the load it refuses an axiom
    /// of `parsed`'s theory the load sets aside and no reader reads
    /// (`Backend::refuse_unread_set_aside`, ticket `constructor-axiom-unread`; k-rust-a8's
    /// ruling of 2026-12-05, NJROUTES `80f611673c`): the backend builds no rule from such an
    /// axiom, so a run over it would answer in a theory without it.
    ///
    /// # Errors
    ///
    /// The refusal of such an axiom, or the backend's refusal to load `parsed`.
    pub fn backend(
        &self,
        parsed: k_rust::kore::ast::Definition,
        module: impl Into<String>,
        options: BackendOptions,
    ) -> Result<Backend, BackendError> {
        let module = module.into();
        Backend::refuse_unread_set_aside(&parsed, &module)?;
        match &self.hooks {
            None => Backend::from_definition(parsed, module, options),
            Some(hooks) => Backend::from_definition_with_hook_table(
                parsed,
                module,
                hooks.table().clone(),
                options,
            ),
        }
    }

    /// `parsed`, this side's compiled KORE, internalized for its main module with the compiler's
    /// rewrite order (`BackendDefinition::internalize_for_source_execution`, krun's route) and
    /// the side's table, as [`Self::backend`], and refusing first, as it does, an axiom the load
    /// sets aside and no reader reads (`Backend::refuse_unread_set_aside`).
    ///
    /// # Errors
    ///
    /// The refusal of such an axiom, or why `parsed` does not internalize.
    pub fn internalize_for_source_execution(
        &self,
        parsed: &k_rust::kore::ast::Definition,
    ) -> Result<BackendDefinition, String> {
        let module = k_rust::kast::identifier::encode(&self.definition.main_module);
        Backend::refuse_unread_set_aside(parsed, &module).map_err(|error| error.to_string())?;
        let order = &self.artifacts.execution_rewrite_order;
        match &self.hooks {
            None => BackendDefinition::internalize_for_source_execution(parsed, &module, order),
            Some(hooks) => BackendDefinition::internalize_for_source_execution_with_hook_table(
                parsed,
                &module,
                order,
                hooks.table().clone(),
            ),
        }
        .map_err(|error| error.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::support;
    use k_rust::{
        definition::Sentence,
        kast::{Sort, Term},
    };
    use kink_patch::{Edit, TermRef};

    /// Each kept patch with the uses every chunk still counts on.
    fn held(validator: &NativeValidator) -> Vec<(Patch, usize)> {
        validator
            .ahead
            .lock()
            .unwrap()
            .iter()
            .map(|kept| (kept.patch.clone(), kept.uses.iter().map(|(_, n)| n).sum()))
            .collect()
    }

    /// `rule`'s `requires` clause replaced by `token`, as a whole-sentence edit.
    fn requires(baseline: &Baseline, rule: &str, token: &str) -> Patch {
        let at = support::rule(baseline, rule);
        let mut replacement = baseline.sentence(&at).unwrap().clone();
        let Sentence::Rule { requires, .. } = &mut replacement else {
            panic!("a rule");
        };
        *requires = Term::Token {
            token: token.into(),
            sort: Sort::new("Bool"),
        };
        Patch::new(vec![Edit::ReplaceSentence { at, replacement }]).unwrap()
    }

    mod kink_tier {
        use super::*;

        /// Re-pin L1-3 and L1-3-fix-1: a mutant compiled ahead is the mutant its `validate` call
        /// compiles alone, a patch given twice is compiled once and taken twice, a refused patch is
        /// not kept (its `validate` call gives the refusal from the calling thread), one worker keeps
        /// nothing, a chunk dropped drops only the uses it added (review L1-3-1 D4), no more than
        /// the kept bound is compiled ahead (review D2), and a clone starts with nothing kept. The
        /// worker count is forced, so a host that allows one compile worker still runs two threads
        /// (review D3).
        #[test]
        #[ignore = "kink"]
        fn compiled_ahead_mutants_are_their_own_compiles_and_refusals_are_not_kept() {
            std::thread::Builder::new()
                .stack_size(16 * 1024 * 1024)
                .spawn(|| {
                    let validator = NativeValidator::bind(
                        support::load("counter.k"),
                        CompileOptions::default(),
                    );
                    let baseline = validator.baseline();
                    let compiles = requires(baseline, "COUNTER.branch", "false");
                    let other = requires(baseline, "COUNTER.branch", "true");
                    let false_term = Term::Token {
                        token: "false".into(),
                        sort: Sort::new("Bool"),
                    };
                    // The requires clause is `B`, not `false`: kink-patch refuses the edit.
                    let refused = Patch::new(vec![Edit::ReplaceTerm {
                        at: TermRef::new(support::rule(baseline, "COUNTER.branch"), [1]),
                        expected: false_term.clone(),
                        replacement: false_term,
                    }])
                    .unwrap();
                    let alone = validator.validate(&compiles);
                    let other_alone = validator.validate(&other);
                    let refusal = validator.validate(&refused);
                    assert!(alone.is_ok(), "{alone:?}");
                    assert!(other_alone.is_ok(), "{other_alone:?}");
                    assert!(refusal.is_err());
                    let bound = 3 * KEPT_PER_WORKER;

                    let none =
                        validator.compile_ahead_on(std::slice::from_ref(&compiles), 1, bound);
                    assert!(
                        held(&validator).is_empty(),
                        "one worker compiles nothing ahead"
                    );
                    drop(none);

                    let chunk = validator.compile_ahead_on(
                        &[compiles.clone(), refused.clone(), compiles.clone()],
                        3,
                        bound,
                    );
                    assert_eq!(held(&validator), vec![(compiles.clone(), 2)]);
                    assert_eq!(validator.validate(&compiles), alone);
                    assert_eq!(held(&validator), vec![(compiles.clone(), 1)]);
                    assert_eq!(validator.validate(&refused), refusal);
                    assert_eq!(validator.clone().validate(&compiles), alone);
                    assert_eq!(
                        held(&validator),
                        vec![(compiles.clone(), 1)],
                        "a clone holds none"
                    );
                    assert_eq!(validator.validate(&compiles), alone);
                    assert!(held(&validator).is_empty());
                    drop(chunk);

                    let first =
                        validator.compile_ahead_on(std::slice::from_ref(&compiles), 3, bound);
                    let second =
                        validator.compile_ahead_on(std::slice::from_ref(&compiles), 3, bound);
                    assert_eq!(
                        held(&validator),
                        vec![(compiles.clone(), 2)],
                        "kept, not recompiled"
                    );
                    drop(second);
                    assert_eq!(
                        held(&validator),
                        vec![(compiles.clone(), 1)],
                        "a chunk drops only the uses it added"
                    );
                    drop(first);
                    assert!(held(&validator).is_empty());
                    assert_eq!(validator.validate(&compiles), alone);

                    let bounded =
                        validator.compile_ahead_on(&[compiles.clone(), other.clone()], 3, 1);
                    assert_eq!(
                        held(&validator),
                        vec![(compiles.clone(), 1)],
                        "no more than the bound is kept"
                    );
                    assert_eq!(validator.validate(&other), other_alone);
                    assert_eq!(validator.validate(&compiles), alone);
                    drop(bounded);

                    // The capped entry point gives the same mutants with whatever the host allows.
                    let capped = validator.compile_ahead(&[compiles.clone(), other.clone()], 3);
                    assert_eq!(validator.validate(&other), other_alone);
                    assert_eq!(validator.validate(&compiles), alone);
                    drop(capped);
                    assert!(held(&validator).is_empty());
                })
                .unwrap()
                .join()
                .unwrap();
        }

        /// Re-pin L1-3-fix-1 (review L1-3-1 D1): a patch of a rule 3000 terms deep, compiled ahead
        /// with 4 workers on their default stacks, gives what `validate` gives on the calling thread,
        /// with no abort. The patch is applied (and its edited rule typed, a recursion without a
        /// stack guard) on the calling thread; a worker only relinks and compiles, which k-rust runs
        /// on stacks sized from the definition. Before the fix the workers applied the patch, and
        /// every depth of 1500 or more overflowed a worker's stack and aborted the process.
        #[test]
        #[ignore = "kink"]
        fn a_deep_edited_rule_compiles_ahead_as_on_the_calling_thread() {
            const DEPTH: usize = 3000;
            std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn(|| {
                    let text = format!(
                        "module DEEP-SYNTAX\n  imports INT-SYNTAX\n  syntax Exp ::= Int\n               \
                         | \"go\" \"(\" Int \")\"\n               > left:\n                 Exp \"+\" \
                         Exp [strict, symbol(add)]\nendmodule\n\nmodule DEEP\n  imports \
                         DEEP-SYNTAX\n  imports INT\n  configuration <k> $PGM:Exp </k>\n  syntax \
                         KResult ::= Int\n  syntax Peano ::= \"z\" | s(Peano)\n  syntax Exp ::= \
                         deep(Peano)\n  rule [add]: I1:Int + I2:Int => I1 +Int I2\n  rule [big]: \
                         go(I:Int) => deep({}z{}) requires I >Int 100\nendmodule\n",
                        "s(".repeat(DEPTH),
                        ")".repeat(DEPTH)
                    );
                    let mut resolver = |_: &str, required: &str| {
                        k_rust::builtin::embedded(required)
                            .ok_or_else(|| format!("{required} is not embedded"))
                    };
                    let baseline = Baseline::load(
                        k_rust::outer::ResolvedSource::new("deep.k", text),
                        "DEEP",
                        None,
                        &mut resolver,
                        &support::options(),
                    )
                    .unwrap();
                    let validator = NativeValidator::bind(baseline, CompileOptions::default());
                    let patch = requires(validator.baseline(), "DEEP.big", "true");
                    let alone = validator.validate(&patch);
                    assert!(alone.is_ok(), "{alone:?}");
                    let chunk = validator.compile_ahead_on(
                        &[patch.clone(), patch.clone()],
                        4,
                        4 * KEPT_PER_WORKER,
                    );
                    assert_eq!(
                        held(&validator),
                        vec![(patch.clone(), 2)],
                        "a worker relinked and compiled the deep mutant"
                    );
                    assert_eq!(validator.validate(&patch), alone);
                    assert_eq!(validator.validate(&patch), alone);
                    drop(chunk);
                })
                .unwrap()
                .join()
                .unwrap();
        }
    }
}
