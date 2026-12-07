//! Kompile layers definition resolution, ordered transformation passes, sort injection, and KORE emission.
//! `compile::transform_loaded_definition` owns the timed stage list; shared equivalence, retargeting, and label-graph algorithms have one home.
//! Kompile and provenance counters measure the variable work named by those algorithms.
//!
//! Pure compilation passes and KORE emission.

#![deny(clippy::wildcard_enum_match_arm)]

mod compile;
mod declaration_facts;
mod fresh_names;
mod hook_signatures;
pub mod initial_configuration;
#[cfg(any(debug_assertions, feature = "kompile-invariant-checks"))]
mod invariants;
mod label_graph;
pub(crate) mod ml_constructs;
mod module_to_kore;
pub(crate) use module_to_kore::BUILTIN_HOOK_NAMESPACES;
pub(crate) use module_to_kore::attribute_value_string;
mod passes;
pub mod pipeline;
mod program_start;
mod retarget;
mod search_pattern;
mod sort_injections;
#[cfg(test)]
pub(crate) mod stage_harness;
mod term_to_kore;
pub mod token_value;
mod view;

pub use compile::{
    CompilationBackend, CompileError, CompileOptions, CompiledKoreArtifacts,
    CompiledProofDefinition, EmittedSentenceProvenance, compile_loaded_definition,
    compile_loaded_definition_for_proof, compile_loaded_definition_timed,
    compile_loaded_definition_with_timings, on_definitions_stack, retain_pattern_sentences,
    retain_runtime_frontend_sentences,
};
pub use fresh_names::GeneratedVariableIdentity;
pub use initial_configuration::{
    AdmittedStart, ConfigurationAssembler, ConfigurationError, ContentReading, KompiledStart,
    ProgramGrammar, StartRefusal, UnlocatableTerm, ValueSortMismatch, program_start_position,
    validate_concrete_kast_input, validate_concrete_kore_pattern, variable_reading_modules,
};
#[cfg(any(debug_assertions, feature = "kompile-invariant-checks"))]
pub use invariants::assert_frontend_pattern;
pub use module_to_kore::{
    DeclarationError, DeclarationModules, ModuleToKoreError, ModuleToKoreOptions,
    declaration_modules, declaration_modules_from_resolved,
    declaration_modules_from_resolved_with_options, encode_kore_label, encode_kore_sort,
    kore_module_name, leave_out_errata, module_to_kore, module_to_kore_from_resolved,
    module_to_kore_from_resolved_with_options, rust_backend_hook_namespaces, standard_kore_prelude,
};
pub use passes::{
    AddImplicitComputationCellError, CheckSimplificationError, ConcretizeCellsError,
    ConstantFoldingError, ExpandMacrosError, ExpandedProgram, GuardOrPatternsError,
    MacroExpansionDefinition, ProgramExpansion, RemoveUnitError, ResolveCommError,
    ResolveContextsError, ResolveFreshConfigConstantsError, ResolveFreshConstantsError,
    ResolveFunError, ResolveFunctionWithConfigError, ResolveHeatCoolError, ResolveIoError,
    ResolveSemanticCastsError, ResolveStrictError, SubsortKItemError, add_cool_like_attributes,
    add_implicit_computation_cell, add_semantics_module, check_simplification_rules,
    concretize_cells, concretize_cells_in_sentence, constant_fold, expand_macros,
    expand_macros_in_term, expand_macros_in_term_with_scope, generate_sort_predicate_rules,
    generate_sort_predicate_syntax, generate_sort_projections, guard_or_patterns,
    minimize_term_construction, number_sentences, propagate_macro_attributes,
    regenerate_sort_predicate_syntax, remove_unit, resolve_anon_vars,
    resolve_anon_vars_in_sentence, resolve_comm, resolve_config_var, resolve_contexts,
    resolve_fresh_config_constants, resolve_fresh_constants, resolve_fun,
    resolve_function_with_config, resolve_heat_cool_attributes, resolve_io, resolve_semantic_casts,
    resolve_semantic_casts_in_sentence, resolve_semantic_casts_with_predicates_in_sentence,
    resolve_strict, subsort_kitem,
};
pub(crate) use passes::{DefinedBody, DefinedInitializer, Injectable, SoleGenerator};
#[cfg(feature = "cli")]
pub(crate) use passes::{Placement, PlacementKind};
pub use program_start::{ProgramStart, ProgramStartError, program_start, refusal_cause};
pub use search_pattern::{
    CellFragmentSplits, CompileSearchPatternError, CompiledSearchPattern, KoreVariableIdentity,
    TokenShadowingVariable, compile_search_pattern, compile_search_pattern_with_splits,
    inline_pattern_attributes,
};
pub use sort_injections::{
    AmbiguousInstance, BranchTyping, GroundCause, GroundInput, InstanceAtFixedSort, PathMap,
    PathTrie, PositionTyping, SentenceSortVariables, SentenceTyper, SentenceTyping,
    SentenceTypingError, SortInjectionError, SortInjector, SortMismatch, UndeterminedCause,
    UndeterminedInstance, UndeterminedSite, add_sort_injections, add_sort_injections_from_resolved,
    add_sort_injections_to_definition, sentence_typing,
};
pub use term_to_kore::{
    TermConversionError, TermConverter, term_to_kore, term_to_kore_from_resolved,
    term_to_kore_from_resolved_with_token_module,
};
