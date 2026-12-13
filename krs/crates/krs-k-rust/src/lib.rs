//! Versioned adapter to the native `k-rust` frontend.
//!
//! [`compile_definition`] is the route from Definition IR to compiled artifacts.
//! It adapts the IR to a native source definition, prepares it through the pinned frontend's structured loader, compiles it, reparses both KORE definitions, and joins sentence provenance.
//! The route does not parse emitted candidate `.k` source.

mod adapter;
mod error;
#[cfg(feature = "lift")]
pub mod lift;
mod provenance;

use std::collections::{BTreeMap, BTreeSet};

use k_rust::kore::ast::Pattern;
use k_rust::{
    builtin,
    definition::{CheckMode as NativeCheckMode, Sentence as NativeSentence},
    kast::Sort as NativeSort,
    kompile,
    kore::parser::parse_definition as parse_kore_definition,
    outer::{LoadOptions as NativeLoadOptions, load_structured},
};
use krs_ir::measure::Timings;
use krs_ir_levels::{DefinitionIr, DefinitionProductionAttribute, DefinitionSentence};

use error::attribute_diagnostics;
use provenance::join_sentence_provenance;

pub use k_rust::definition::Definition as NativeDefinition;
/// The KORE names k-rust's compilation gives a K label (`<env>` is
/// `Lbl'-LT-'env'-GT-'`) and a K sort (`Id` is `SortId`).
pub use k_rust::kast::identifier::{encode_label as kore_label, encode_sort_name as kore_sort};
pub use k_rust::kompile::EmittedSentenceProvenance;
pub use k_rust::outer::LoadedDefinition;
pub use k_rust::provenance::{GeneratingPass, InputAddress, InputSentenceKind, InputSpace};
pub use k_rust::timings::PhaseTimings as NativePhaseTimings;

pub use adapter::{
    AdaptedDefinition, AdapterError, NativeNodePlace, OriginMapping, SentenceNodeRole,
    SentenceProducer, adapt_definition, adapt_definition_for, adapt_spec_definition,
};
pub use error::{
    CompileError, DefinitionCompileError, DiagnosticSeverity, FrontendDiagnostic, PreparationError,
    SourceLocation, diagnostic_source_map_key,
};
pub use provenance::{Author, EmittedProvenance, ProvenanceError, SentenceProvenance};

/// The K builtin sources the native frontend embeds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrontendPin {
    /// K release whose builtin sources are embedded by `k-rust`.
    pub k_version: &'static str,
    /// Exact upstream K source revision embedded by `k-rust`.
    pub k_source_revision: &'static str,
}

/// The native frontend compatibility unit verified by this adapter.
pub const FRONTEND_PIN: FrontendPin = FrontendPin {
    k_version: "7.1.337",
    k_source_revision: "4a46d1231473b599c699160132fd6e76a5c46406",
};

/// Backend-specific KORE dialect requested from the frontend.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Backend {
    /// Emit KORE for the LLVM backend.
    #[default]
    Llvm,
    /// Emit symbolic KORE for the Rust backend through the historical Haskell compatibility name.
    ///
    /// upstream k-rust/backend-haskell-spelling (reviewed, not a request): the
    /// name is a KRS choice; it maps to k-rust's `CompilationBackend::Rust`.
    Haskell,
}

impl Backend {
    /// Every backend, in command-line catalog order.
    pub const ALL: [Self; 2] = [Self::Llvm, Self::Haskell];

    /// Returns the command-line spelling of this backend.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Llvm => "llvm",
            Self::Haskell => "haskell",
        }
    }

    /// Returns whether this backend consumes claims.
    ///
    /// Claims are proof obligations. A concrete execution backend has no
    /// prover, so compilation for it omits every claim rather than rejecting
    /// the semantics that carry them.
    #[must_use]
    pub const fn proves_claims(self) -> bool {
        matches!(self, Self::Haskell)
    }
}

/// Capabilities of this adapter build.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrontendCapabilities {
    /// Backend dialects accepted by [`compile_loaded_definition`].
    pub backends: &'static [Backend],
    /// Availability of Z3-backed ambiguity inference.
    pub z3_inference: CapabilityAvailability,
    /// Availability of KRS-owned invariant-preserving structured `Definition`
    /// preparation over the pinned public primitives.
    pub structured_definition_preparation: CapabilityAvailability,
}

impl FrontendCapabilities {
    /// Returns whether this build can emit KORE for `backend`.
    #[must_use]
    pub fn supports_backend(self, backend: Backend) -> bool {
        self.backends.contains(&backend)
    }
}

/// Availability of an optional native frontend capability.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CapabilityAvailability {
    /// The capability is compiled in and supported by this adapter.
    Available,
    /// The capability is unavailable for the stated reason.
    Unavailable(&'static str),
}

/// A route that runs a KRS definition, for the backend capability table (V8).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Route {
    /// The in-process k-rust backend on symbolic KORE (`krs build --backend haskell`, `krs prove`).
    NativeRust,
    /// The in-process k-rust frontend emitting LLVM KORE (`krs build --backend llvm`).
    NativeLlvm,
    /// Java K's LLVM backend on the emitted `.k` (reference gates).
    JavaLlvmReference,
    /// Java K's Haskell backend on the emitted `.k` (reference proofs).
    JavaHaskellReference,
    /// The browser lesson worker.
    Browser,
}

impl Route {
    /// Every route, in table order.
    pub const ALL: [Self; 5] = [
        Self::NativeRust,
        Self::NativeLlvm,
        Self::JavaLlvmReference,
        Self::JavaHaskellReference,
        Self::Browser,
    ];

    /// The stable route name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::NativeRust => "native-rust",
            Self::NativeLlvm => "native-llvm",
            Self::JavaLlvmReference => "java-llvm-reference",
            Self::JavaHaskellReference => "java-haskell-reference",
            Self::Browser => "browser",
        }
    }

    /// The route with the given stable name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|route| route.name() == name)
    }

    /// The native route that compiles for `backend`.
    #[must_use]
    pub const fn native(backend: Backend) -> Self {
        match backend {
            Backend::Llvm => Self::NativeLlvm,
            Backend::Haskell => Self::NativeRust,
        }
    }
}

/// One row of the backend capability table: a feature and the routes that lack it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RouteCapability {
    /// Stable feature name, as `krs_compiler::capability::CapabilityFeature::name` spells it.
    pub feature: &'static str,
    /// Routes that cannot run the feature.
    pub unavailable_on: &'static [Route],
    /// Why, and what to run instead; the refusal message ends with it.
    pub reason: &'static str,
    /// Where the limitation is recorded.
    pub evidence: &'static str,
}

/// The backend capability table, one row per feature (append-only).
pub const ROUTE_CAPABILITIES: &[RouteCapability] = &[
    // upstream k/anywhere-rules-on-haskell (reviewed, not a request: K's documented choice).
    RouteCapability {
        feature: "AnywhereRule",
        unavailable_on: &[Route::JavaHaskellReference],
        reason: "K 7.1.337's Haskell backend rejects them (and --allow-anywhere-haskell would drop them); run this on the LLVM or k-rust route",
        evidence: "Java kompile --backend haskell refuses an `anywhere` rule unless --allow-anywhere-haskell, which drops it; k-rust implements anywhere rules (docs/compatibility.md)",
    },
    // Conservative until a native run of a ground Float application is gated.
    RouteCapability {
        feature: "GroundFloatFolding",
        unavailable_on: &[Route::NativeRust, Route::NativeLlvm, Route::Browser],
        reason: "the native frontend folds ground Float applications through k-rust's backend, which no native run of KRS has been checked against yet; bind a variable or write the folded literal",
        evidence: "the fold computes ground binary32 and binary64 Float applications the backend evaluates, through the backend's evaluation entry, in every build, and leaves every other one as written for execution, which does not compute it either (crates/k-rust/src/kompile/passes/constant_folding.rs; docs/compatibility.md, Constant folding); this row is conservative until a native run of one is gated",
    },
    // upstream k-rust/float-beyond-binary64
    RouteCapability {
        feature: "FloatPrecisionBeyondBinary64",
        unavailable_on: &[Route::NativeRust, Route::NativeLlvm, Route::Browser],
        reason: "k-rust evaluates Float only as binary32 (p24x8, f32) and binary64 (p53x11, f64); run this on Java K's LLVM backend",
        evidence: "k-rust k-rust-backend builtin/float.rs computes only binary32 and binary64: a Float of another format, a program literal or a run-time format argument included, ends the run with the unsupported-hook outcome naming the hook and the format (docs/compatibility.md, Backend scope)",
    },
    // upstream k-rust/console-write-through-execute: the backend API performs no host IO.
    RouteCapability {
        feature: "ConsoleIO",
        unavailable_on: &[Route::Browser],
        reason: "the browser route has no standard input or output; run it with `krs run` or Java K's krun",
        evidence: "the browser lesson runtime executes requests through the k-rust backend API, which performs no host IO (k-rust docs/compatibility.md, Backend scope: RPC does not perform host IO)",
    },
    // upstream k/llvm-no-existentials (reviewed, not a request: concrete execution by design).
    RouteCapability {
        feature: "RuleExistential",
        unavailable_on: &[Route::NativeLlvm, Route::JavaLlvmReference],
        reason: "concrete (LLVM) execution cannot run a rule whose result is a symbolic value; build with --backend haskell",
        evidence: "Java kompile --backend llvm rejects a rule with a `?X` right-hand-side variable (K tutorial lesson 1.21); the Haskell backend and k-rust execute it symbolically (k-rust docs/compatibility.md, Frontend policy: existential right-hand-side variables follow K's Haskell policy)",
    },
    // upstream k/llvm-kompile-parametric-function-segfault
    RouteCapability {
        feature: "ParametricFunctionEquations",
        unavailable_on: &[Route::NativeLlvm, Route::JavaLlvmReference],
        reason: "backend llvm cannot compile equations of a parametric function (K 7.1.337's llvm-kompile crashes on them, from Java K's KORE and from k-rust's alike); build with --backend haskell",
        evidence: "llvm-kompile 7.1.337 exits 139 (segmentation fault) on `syntax {S} S ::= choose(Bool, S, S) [function, total]` with one equation per instance, both on Java kompile's KORE (KF-027 probe, 2026-10-09) and on the native LLVM KORE that `krs build --backend llvm` writes for tests/sorts-algebra's functions package with this row lifted (k-rust 195a7718, probe 2026-10-10: llvm-kompile-matching succeeds, then llvm-kompile segfaults; the constructors package's native LLVM KORE compiles)",
    },
    // upstream haskell-backend/parametric-constructor-rejected-at-validation
    RouteCapability {
        feature: "ParametricConstructorSchema",
        unavailable_on: &[Route::JavaHaskellReference],
        reason: "K 7.1.337's Haskell backend rejects a parametric constructor when it validates the compiled definition; run this on the LLVM or k-rust route",
        evidence: "kompile --backend haskell 7.1.337 exits 113 (\"Haskell backend reported errors validating compiled definition\") on `syntax {S} S ::= wrap(S)`, which kompile --backend llvm accepts and runs (KF-027 probe, 2026-10-09)",
    },
    // upstream k-rust/user-algebraic-matching, k/llvm-user-algebraic-axioms-silently-free,
    // haskell-backend/user-algebraic-function-equations-rejected
    RouteCapability {
        feature: "UserAlgebraicMatching",
        unavailable_on: &Route::ALL,
        reason: "no pinned backend matches modulo user-declared `assoc`, `comm`, `idem`, or `unit` axioms; use the builtin List, Set, or Map sorts, whose hooks implement them",
        evidence: "reserved for KF-019, which KRS does not implement: on `syntax Bag ::= Bag \"&\" Bag [assoc, comm, unit(bagNil)]` Java K 7.1.337's LLVM backend matches the symbol as a free constructor (the axioms are silently weakened), kore-exec rejects function equations over it, and k-rust emits the axioms but neither matches nor refutes modulo them, so a variable-free run halts on an undecided match naming the pair (docs/compatibility.md, User productions with `assoc`, `comm`, `idem` or `unit`)",
    },
    // upstream k-rust/console-write-through-execute
    RouteCapability {
        feature: "ConsoleWriteHook",
        unavailable_on: &[Route::NativeRust, Route::Browser],
        reason: "the in-process k-rust backend gives `#write` and `#putc` no console state, so they cannot run; append to a `stream = \"stdout\"` cell instead, or run the emitted K with Java K's krun or build with --backend llvm",
        evidence: "k-rust docs/compatibility.md (Backend scope, console IO): only ordinary committed execution performs IO.write and IO.putc, pure simplification gets no console state, and RPC performs no host IO; at k-rust 195a7718 `krs run` stopped with `unsupported-hook` after rewriting to `#write(1, \"hi\\n\")` (probe, 2026-10-10). llvm-kompile 7.1.337 on the same definition's native LLVM KORE built an interpreter that printed `hi` and `A`, as Java K's krun does, so native-llvm keeps them",
    },
    // A frontend limit, not a meaning: a restriction chooses where an equation is used, and
    // k-rust's evaluator keeps an application whose restricted instance it sets aside, so no
    // equation of a lower priority applies in its place.
    RouteCapability {
        feature: "PartialEquationRestriction",
        unavailable_on: &[Route::JavaLlvmReference, Route::JavaHaskellReference],
        reason: "K 7.1.337's frontend takes `concrete` or `symbolic` on a function's equation only bare, and only when every equation of the function carries the same bare key; run this on the k-rust or native LLVM route, or make the restricted equation a simplification",
        evidence: "Java kompile 7.1.337 refuses such a definition with `Found concrete attribute without simplification attribute on function with one or more non-concrete rules` (and the `symbolic` form), as K's regression cases checks/concrete.k and issue-3385 expect (scripts/conformance/expectations.toml); k-rust compiles them and applies each restricted equation where its restriction holds (krs/crates/krs-cli/tests/restricted_equations.rs)",
    },
    // A project hook's meaning is the package's hook module, a wasm module only k-rust's
    // backend loads: a route without it would run the function as an unknown hook.
    RouteCapability {
        feature: "ProjectHook",
        unavailable_on: &[
            Route::NativeLlvm,
            Route::JavaLlvmReference,
            Route::JavaHaskellReference,
        ],
        reason: "the function is computed by the package's hook module, which only the in-process k-rust backend loads; run this with `krs run`, `krs search` or `krs prove` on the k-rust route",
        evidence: "a project hook names a hook in the package's own namespace (`[package.metadata.krs] hooks = { crate, namespace }`), which neither Java K's LLVM and Haskell backends nor llvm-kompile implement; its implementation is the package's hooks crate built as a wasm module for k-rust's hook interface (k-rust-hooks), which only k-rust's backend loads",
    },
    // A frontend limit, not a meaning: each token production keeps its own `prec`
    // (kk:t429-token-two-prec-int-syntax), and the Java K routes compile the emitted K with a
    // kompile that keys a regex token by its text.
    RouteCapability {
        feature: "KTokenRegexOtherPrecedence",
        unavailable_on: &[Route::JavaLlvmReference, Route::JavaHaskellReference],
        reason: "K 7.1.337's kompile keys a regex token by its text and refuses the emitted definition (\"Inconsistent token precedence detected\"), though the text is valid K and each token production keeps its own `prec` (kk:t429-token-two-prec-int-syntax); run this on the k-rust or native LLVM route, or give the regex K's own `prec` for it or another spelling",
        evidence: "kompile 7.1.337 refuses kk:t429-token-two-prec-int-syntax, whose ruling (settled, per-production) is that the text is valid, with \"Inconsistent token precedence detected\" (krs/semantics/kore/texts/t429-token-two-prec-int-syntax/kompile.txt); k-rust gives each token production its own `prec` (crates/k-rust/src/inner/parser/scanner.rs, LexemeIdentity), and the grammar-lexing gate runs the token-k-regex fixture through `krs run`",
    },
    // A k-rust token-regex extension pinned to Unicode 16.0.0: Java K's regex parser treats `\p`
    // as a literal `p` and reads `{Name}` as a lexical reference.
    RouteCapability {
        feature: "UnicodeRegexProperty",
        unavailable_on: &[Route::JavaLlvmReference, Route::JavaHaskellReference],
        reason: "K 7.1.337's kompile does not support Unicode property escapes (`\\p{...}` / `\\P{...}`) in token, lexical, or layout regexes; run this on the k-rust, native LLVM, or browser route",
        evidence: "k-rust-regex supports curated Unicode 16.0.0 property escapes (XID_Start, XID_Continue, ID_Start, ID_Continue, White_Space, and Unicode general categories) across native, WebAssembly, and generated Flex scanners (docs/compatibility.md, Token-regex escapes); Java K 7.1.337 has no Unicode property escape syntax",
    },
    // A k-rust token-regex extension: Java K's regex parser treats `\A` as a literal `A`,
    // not as a byte-0 start-of-input anchor.
    RouteCapability {
        feature: "StartOfInputRegexAnchor",
        unavailable_on: &[Route::JavaLlvmReference, Route::JavaHaskellReference],
        reason: "K 7.1.337's kompile does not support the start-of-input anchor (`\\A`) in token or layout regexes; run this on the k-rust, native LLVM, or browser route",
        evidence: "k-rust-regex supports the leading byte-0 start-of-input anchor `\\A` across native, WebAssembly, and generated Flex scanners (docs/compatibility.md, Token-regex escapes); Java K 7.1.337 has no `\\A` anchor syntax",
    },
];

/// Whether `route` can run `feature`; a feature without a row is available everywhere.
#[must_use]
pub fn route_capability(feature: &str, route: Route) -> CapabilityAvailability {
    ROUTE_CAPABILITIES
        .iter()
        .find(|row| row.feature == feature && row.unavailable_on.contains(&route))
        .map_or(CapabilityAvailability::Available, |row| {
            CapabilityAvailability::Unavailable(row.reason)
        })
}

const SUPPORTED_BACKENDS: &[Backend] = &[Backend::Llvm, Backend::Haskell];

/// Capabilities compiled into the k-rust frontend and supplied by this adapter.
pub const FRONTEND_CAPABILITIES: FrontendCapabilities = FrontendCapabilities {
    backends: SUPPORTED_BACKENDS,
    z3_inference: if k_rust::Z3_INFERENCE {
        CapabilityAvailability::Available
    } else {
        CapabilityAvailability::Unavailable("k-rust is built without the z3-inference feature")
    },
    structured_definition_preparation: CapabilityAvailability::Available,
};

/// Options for compiling a prepared definition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompileOptions {
    /// Backend-specific KORE dialect to emit.
    pub backend: Backend,
    /// Pretty-printer width for textual KORE artifacts.
    pub kore_width: usize,
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            backend: Backend::Llvm,
            kore_width: 100,
        }
    }
}

/// Textual KORE artifacts emitted by the native frontend.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledArtifacts {
    /// Semantics definition consumed by a backend.
    pub definition_kore: String,
    /// Syntax-only definition used by parser tooling.
    pub syntax_definition_kore: String,
    /// Compiled macro rules.
    pub macros_kore: String,
    /// Non-fatal frontend diagnostics.
    pub diagnostics: Vec<FrontendDiagnostic>,
    /// Rule and claim identities joined to KRS source origins.
    pub sentence_provenance: SentenceProvenance,
    /// Claims left out because the backend does not prove them.
    pub omitted_claims: usize,
    /// Each defaulted input's default ([`Self::input_defaults`]).
    pub input_defaults: BTreeMap<String, Pattern>,
}

impl CompiledArtifacts {
    /// The declared default of each input that has one (`#[k::config_var(name = "N", default =
    /// D)]`), keyed by the input's K name without `$` (`N`): the KORE pattern a run binds `$N` to
    /// when it binds no value for it. Each is the default's term lowered by the lowering the
    /// initializer's terms get: adapted as an initializer's term, then sort-injected and
    /// converted over the prepared definition, at the input's declared sort (an injection where
    /// the default's own sort is a strict subsort of it). A function application stays an
    /// application, which the backend's initialization evaluates. The emitted K is unchanged:
    /// K's configuration declares no defaults.
    #[must_use]
    pub const fn input_defaults(&self) -> &BTreeMap<String, Pattern> {
        &self.input_defaults
    }
}

/// Textual KORE artifacts with the native, unjoined input relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RawCompiledArtifacts {
    /// Semantics definition consumed by a backend.
    pub definition_kore: String,
    /// Syntax-only definition used by parser tooling.
    pub syntax_definition_kore: String,
    /// Compiled macro rules.
    pub macros_kore: String,
    /// Non-fatal frontend diagnostics.
    pub diagnostics: Vec<FrontendDiagnostic>,
    /// Native rule and claim relation, keyed by `UNIQUE_ID`.
    pub sentence_provenance: BTreeMap<String, EmittedSentenceProvenance>,
    /// Configuration variable sorts in the compiled main module.
    pub configuration_variables: BTreeMap<String, NativeSort>,
}

/// Frontend source and configuration metadata retained for surface parsing.
#[derive(Clone, Debug)]
pub struct ConfigurationContext {
    /// Prepared frontend definition used by the compiler.
    pub frontend_definition: NativeDefinition,
    /// Source table the prepared definition's origin receipts index, which its provenance JSON encoding needs.
    pub source_table: k_rust::provenance::SourceTable,
    /// Configuration variable sorts collected after compiler transformations.
    pub configuration_variables: BTreeMap<String, NativeSort>,
}

/// Prepare one structurally adapted definition through the public structured
/// loader. The loader establishes the bundled prelude, backend filtering,
/// source-file set, configuration expansion, and graph invariants without
/// parsing emitted KRS `.k` source.
///
/// # Errors
///
/// Returns the complete typed rejection when the pinned loader, configuration expander, or resolver rejects the graph.
pub fn prepare_definition(
    definition: NativeDefinition,
    backend: Backend,
) -> Result<LoadedDefinition, PreparationError> {
    let prelude = builtin::embedded("prelude.md").ok_or(PreparationError::MissingPrelude)?;
    let excluded = match backend {
        Backend::Llvm => kompile::CompilationBackend::Llvm.excluded_module_attribute(),
        // upstream k-rust/backend-haskell-spelling (reviewed, not a request).
        Backend::Haskell => kompile::CompilationBackend::Rust.excluded_module_attribute(),
    };
    load_structured(
        definition,
        &NativeLoadOptions {
            implicit_sources: vec![prelude],
            excluded_module_attributes: vec![excluded.to_owned()],
            ..NativeLoadOptions::default()
        },
    )
    .map_err(PreparationError::from)
}

/// Compile schema-9 Definition IR through the permanent native boundary.
///
/// # Errors
///
/// Returns an adapter, preparation, compilation, or KORE-reparse error without
/// invoking a filesystem-backed K tool or parsing emitted candidate source.
pub fn compile_definition(
    ir: &DefinitionIr,
    options: CompileOptions,
) -> Result<CompiledArtifacts, DefinitionCompileError> {
    compile_definition_timed(ir, options, &mut Timings::disabled())
}

/// [`compile_definition`] recording `native.*` spans in `timings`, with
/// k-rust's own phase list nested unchanged under `native.compile` (see
/// [`krs_ir::measure`]).
///
/// # Errors
///
/// Fails exactly when [`compile_definition`] fails.
pub fn compile_definition_timed(
    ir: &DefinitionIr,
    options: CompileOptions,
    timings: &mut Timings,
) -> Result<CompiledArtifacts, DefinitionCompileError> {
    compile_definition_with_context_timed(ir, options, timings).map(|(artifacts, _)| artifacts)
}

/// Compile Definition IR and retain the matching frontend configuration context.
///
/// # Errors
///
/// Fails exactly when [`compile_definition_timed`] fails.
pub fn compile_definition_with_context_timed(
    ir: &DefinitionIr,
    options: CompileOptions,
    timings: &mut Timings,
) -> Result<(CompiledArtifacts, ConfigurationContext), DefinitionCompileError> {
    compile_ir(ir, None, options, timings)
}

/// Compile the proof definition of one author spec module (KF-041), as
/// `kprove --spec-module` reads it: the spec module is the main module, and
/// the definition's main module is checked as the definition. Catalog-derived builtin
/// dependencies of the selected specification are loaded into that definition context;
/// authored specification modules still add no semantic rules or syntax beyond tokens.
///
/// # Errors
///
/// Fails as [`compile_definition_with_context_timed`] does, and with an adapter
/// error when `spec_module` names no spec module.
pub fn compile_spec_definition_with_context_timed(
    ir: &DefinitionIr,
    spec_module: &str,
    options: CompileOptions,
    timings: &mut Timings,
) -> Result<(CompiledArtifacts, ConfigurationContext), DefinitionCompileError> {
    compile_ir(ir, Some(spec_module), options, timings)
}

/// `error`, or, when it is a parse error in a rule's text and the definition has `raw_k!`
/// sentences, the same error from the copy whose raw sentences carry their message names
/// ([`AdaptedDefinition::with_raw_message_names`]). The native loader names a sentence whose text
/// it cannot parse only by the sentence's attributes, and a raw sentence's attributes say only its
/// place, which another raw sentence of its file shares. The copy differs in those names alone,
/// so its load fails at the same text, and names it.
fn name_raw_parse_error(
    adapted: &AdaptedDefinition,
    error: PreparationError,
    backend: Backend,
) -> PreparationError {
    if !error.is_rule_parse_error() {
        return error;
    }
    let Some(named) = adapted.with_raw_message_names() else {
        return error;
    };
    match prepare_definition(named, backend) {
        Err(named) if named.is_rule_parse_error() => named,
        Ok(_) | Err(_) => error,
    }
}

fn compile_ir(
    ir: &DefinitionIr,
    spec_module: Option<&str>,
    options: CompileOptions,
    timings: &mut Timings,
) -> Result<(CompiledArtifacts, ConfigurationContext), DefinitionCompileError> {
    let adapted = timings.try_span("native.adapt", |_| {
        match spec_module {
            None => adapt_definition_for(ir, options.backend),
            Some(spec_module) => adapter::adapt_spec_definition(ir, spec_module),
        }
        .map_err(DefinitionCompileError::Adapter)
    })?;
    let loaded = timings.try_span("native.prepare", |_| {
        prepare_definition(adapted.definition.clone(), options.backend).map_err(|error| {
            let mut error = name_raw_parse_error(&adapted, error, options.backend);
            error.resolve_diagnostics(adapted.origins());
            error.resolve_raw_parse_error(ir);
            DefinitionCompileError::Preparation(error)
        })
    })?;
    let mut artifacts = timings.try_span("native.compile", |timings| {
        let definition_module = spec_module.map(|_| ir.main_module().as_str().to_owned());
        // k-rust appends the stages that ran on failure too, so a failed
        // compile keeps its children.
        let mut phases = NativePhaseTimings::default();
        let compiled = compile_loaded_definition_with(
            &loaded,
            options,
            definition_module,
            &project_hook_namespaces(ir),
            &mut phases,
        );
        for phase in phases.phases {
            timings.record(phase.name, phase.seconds, phase.depth);
        }
        compiled.map_err(|mut error| {
            attribute_diagnostics(adapted.origins(), &mut error.diagnostics);
            DefinitionCompileError::Compile(error)
        })
    })?;
    attribute_diagnostics(adapted.origins(), &mut artifacts.diagnostics);
    timings.try_span("native.reparse.definition", |_| {
        parse_kore_definition(&artifacts.definition_kore).map_err(|error| {
            DefinitionCompileError::KoreReparse {
                artifact: "definition.kore",
                error,
            }
        })
    })?;
    timings.try_span("native.reparse.syntax", |_| {
        parse_kore_definition(&artifacts.syntax_definition_kore).map_err(|error| {
            DefinitionCompileError::KoreReparse {
                artifact: "syntaxDefinition.kore",
                error,
            }
        })
    })?;
    let sentence_provenance = timings.try_span("native.provenance", |_| {
        join_sentence_provenance(ir, &adapted, &loaded, &artifacts.sentence_provenance)
            .map_err(DefinitionCompileError::Provenance)
    })?;
    let input_defaults = lower_input_defaults(&loaded, &adapted.input_defaults)?;
    let loaded = loaded.into_parts();
    let context = ConfigurationContext {
        frontend_definition: loaded.definition,
        source_table: loaded.source_table,
        configuration_variables: artifacts.configuration_variables,
    };
    Ok((
        CompiledArtifacts {
            definition_kore: artifacts.definition_kore,
            syntax_definition_kore: artifacts.syntax_definition_kore,
            macros_kore: artifacts.macros_kore,
            diagnostics: artifacts.diagnostics,
            sentence_provenance,
            omitted_claims: adapted.omitted_claims,
            input_defaults,
        },
        context,
    ))
}

/// The KORE of each input's default ([`CompiledArtifacts::input_defaults`]): the adapted term,
/// with the injections its positions need at the input's declared sort, converted over the
/// prepared definition's main module, as the initializer's terms are once compiled. The compiler
/// admits only defaults built from the definition's constructors, functions, collection
/// operations and tokens, which this conversion lowers; a failure is KRS's own.
fn lower_input_defaults(
    loaded: &LoadedDefinition,
    defaults: &BTreeMap<String, adapter::InputDefault>,
) -> Result<BTreeMap<String, Pattern>, DefinitionCompileError> {
    if defaults.is_empty() {
        return Ok(BTreeMap::new());
    }
    let resolved = loaded.resolved();
    let main = loaded.definition().main_module.as_str();
    let failure = |variable: &str, reason: String| DefinitionCompileError::InputDefault {
        variable: variable.to_owned(),
        reason,
    };
    let injector = kompile::SortInjector::new(resolved, main).map_err(|error| {
        failure(
            defaults.keys().next().map_or("", String::as_str),
            error.to_string(),
        )
    })?;
    defaults
        .iter()
        .map(|(variable, default)| {
            let term = injector
                .inject(&default.term, &default.sort)
                .map_err(|error| failure(variable, error.to_string()))?;
            let pattern =
                kompile::term_to_kore_from_resolved_with_token_module(resolved, main, main, &term)
                    .map_err(|error| failure(variable, error.to_string()))?;
            Ok((variable.clone(), pattern))
        })
        .collect()
}

/// Compile an already-prepared native definition to textual KORE and its raw
/// input-address relation.
///
/// `loaded` must have been prepared with the backend-specific module filter
/// returned by `k-rust` and must contain a resolved graph consistent with its
/// flat definition. This adapter intentionally does not expose an unchecked
/// structured-definition preparation shortcut.
/// The raw relation is not joined to KRS origins because this route has no
/// `OriginMapping`; use [`compile_definition`] for the joined relation.
///
/// # Errors
///
/// Returns [`CompileError`] with the precise native pipeline stage and any
/// structured diagnostics when the frontend rejects the definition.
pub fn compile_loaded_definition(
    loaded: &LoadedDefinition,
    options: CompileOptions,
) -> Result<RawCompiledArtifacts, CompileError> {
    compile_loaded_definition_timed(loaded, options).map(|(artifacts, _)| artifacts)
}

/// [`compile_loaded_definition`] that also returns k-rust's wall-clock phase
/// timings in pipeline order. k-rust records them unconditionally, so this
/// costs nothing over the untimed call.
///
/// # Errors
///
/// Fails exactly when [`compile_loaded_definition`] fails.
pub fn compile_loaded_definition_timed(
    loaded: &LoadedDefinition,
    options: CompileOptions,
) -> Result<(RawCompiledArtifacts, NativePhaseTimings), CompileError> {
    let mut phases = NativePhaseTimings::default();
    compile_loaded_definition_with(loaded, options, None, &BTreeSet::new(), &mut phases)
        .map(|artifacts| (artifacts, phases))
}

/// The namespaces of the project hooks (`hook = my_hooks::f`) the productions of `ir` name: the
/// namespaces the package declares its hooks crates serve, whose hook modules compute those
/// productions' functions.
pub(crate) fn project_hook_namespaces(ir: &DefinitionIr) -> BTreeSet<String> {
    ir.modules()
        .iter()
        .flat_map(krs_ir_levels::DefinitionModule::sentences)
        .filter_map(|sentence| match sentence {
            DefinitionSentence::Production(production) => Some(production.attributes()),
            _ => None,
        })
        .flatten()
        .filter_map(|attribute| match attribute {
            DefinitionProductionAttribute::ProjectHook { namespace, .. } => Some(namespace.clone()),
            _ => None,
        })
        .collect()
}

/// The hook namespaces a definition compiled for `backend` admits as hooked symbols beyond K's
/// builtin set: exactly the namespaces of the hook table the definition is evaluated with.
///
/// On the in-process k-rust backend that table is the default table together with one provider
/// per hook module of `project_namespaces` (`krs_exec`'s `hook_table`), so both are admitted,
/// and a project hook's production is declared hooked by the `hook{}("NS.name")` its module
/// serves. LLVM's table serves no hook module: the route refuses a project hook
/// ([`ROUTE_CAPABILITIES`], `ProjectHook`), and its default stays the namespaces it serves.
pub(crate) fn admitted_hook_namespaces(
    backend: Backend,
    project_namespaces: &BTreeSet<String>,
) -> Vec<String> {
    match backend {
        Backend::Llvm => kompile::CompilationBackend::Llvm.default_hook_namespaces(),
        // upstream k-rust/backend-haskell-spelling (reviewed, not a request).
        Backend::Haskell => {
            kompile::CompilationBackend::Rust.admitted_hook_namespaces(project_namespaces)
        }
    }
}

/// [`compile_loaded_definition`], checking a proof definition whose
/// definition module is `definition_module` when one is given (an author spec
/// module's proof definition, KF-041), admitting the hook namespaces of
/// `project_namespaces` ([`admitted_hook_namespaces`]), and appending every
/// k-rust stage that ran to `phases`, whether the compile succeeds or fails.
fn compile_loaded_definition_with(
    loaded: &LoadedDefinition,
    options: CompileOptions,
    definition_module: Option<String>,
    project_namespaces: &BTreeSet<String>,
    phases: &mut NativePhaseTimings,
) -> Result<RawCompiledArtifacts, CompileError> {
    let backend = match options.backend {
        Backend::Llvm => kompile::CompilationBackend::Llvm,
        // upstream k-rust/backend-haskell-spelling (reviewed, not a request).
        Backend::Haskell => kompile::CompilationBackend::Rust,
    };
    let artifacts = kompile::compile_loaded_definition_with_timings(
        loaded,
        kompile::CompileOptions {
            backend,
            kore_width: options.kore_width,
            // A claim that neither it nor its module marks one-path or all-path
            // (from Definition IR only a `raw_k!` claim: the adapter writes the
            // attribute on every structured claim; a definition loaded from K text
            // may hold any) has no claim type in its K text
            // (kk:t230-claim-reading (d)), and its KORE carries the type only in the
            // name of the modality alias around its right side ([ruling.kore] (1)).
            // Without the alias the sentence states no reachability at all, so the
            // claim is written with the all-path alias, the registry's decided
            // reading `claim-all-path` of `claim-without-path-attribute`, and lists
            // that reading, which its proof records (strict mode stops at it).
            default_claims_to_all_path: true,
            // upstream k-rust/krypto-hook-namespace (fixed): `Some` replaces the
            // target's default namespaces rather than extending them, so this is
            // the default list (`CompilationBackend::default_hook_namespaces`, on
            // the Rust backend the default hook table's) followed by the project
            // namespaces; without a project hook it is the default list itself.
            hook_namespaces: Some(admitted_hook_namespaces(
                options.backend,
                project_namespaces,
            )),
            // Definition IR represents a self-contained proof unit: when it
            // contains claims, the semantics and specification intentionally
            // share the selected main module. Tell the upstream checker to use
            // its explicit colocated-proof policy; claim-free inputs retain the
            // stricter definition-only policy.
            check_mode: if let Some(definition_module) = definition_module {
                NativeCheckMode::Proof { definition_module }
            } else if loaded.definition().modules.iter().any(|module| {
                module
                    .local_sentences
                    .iter()
                    .any(|sentence| matches!(**sentence, NativeSentence::Claim { .. }))
            }) {
                NativeCheckMode::Proof {
                    definition_module: loaded.definition().main_module.clone(),
                }
            } else {
                NativeCheckMode::Definition
            },
            ..kompile::CompileOptions::default()
        },
        phases,
    )
    .map_err(CompileError::from)?;

    Ok(RawCompiledArtifacts {
        definition_kore: artifacts.definition_kore,
        syntax_definition_kore: artifacts.syntax_definition_kore,
        macros_kore: artifacts.macros_kore,
        diagnostics: artifacts.diagnostics.iter().map(Into::into).collect(),
        sentence_provenance: artifacts.sentence_provenance,
        configuration_variables: artifacts.configuration_variables,
    })
}

#[cfg(test)]
mod test_fixtures;
#[cfg(test)]
mod tests;
