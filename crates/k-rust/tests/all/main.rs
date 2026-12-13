//! k-rust's integration tests, as one test binary: each file of this directory is a module here.
//!
//! One binary links the crate, its dependencies and static Z3 once for all of them, instead of
//! once per file. A new test goes in this directory with a `mod` line below (with the file's
//! `#[cfg(feature = ...)]`, if it has one); `cargo test --test all -- NAME::` runs one module.
//! A file at the top of `tests/` builds as a binary of its own: `tests/separate.toml` names each
//! such file with the reason it cannot be a module here, and `test_layout` fails on any other.

// The helpers under `tests/support/` are modules of every test file that uses them, as they were
// when each file was a binary of its own.
#![allow(clippy::duplicate_mod)]

mod amendments;
mod attribute_records;
#[cfg(feature = "cli")]
mod backend_tests_followups;
mod binding_guards;
mod bubble_cache_timing;
mod build_agreement;
mod build_identity;
mod cancellation_contract;
#[cfg(feature = "z3-inference")]
mod canonical_answer_cell;
mod cell_completion_invariants;
mod cell_less_bound;
#[cfg(feature = "cli")]
mod cli;
mod collection_leaf_contract;
mod collection_roles;
mod compilation_selection;
mod compile_concurrency;
mod compile_determinism;
mod condition_records;
mod conformance_ratchet;
mod contradicted_claims;
#[cfg(feature = "cli")]
mod definedness_classes;
mod definition_catalog;
mod definition_checks;
mod definition_configuration;
mod definition_equivalence;
mod definition_json;
mod definition_properties;
mod definition_regex;
mod definition_relations;
mod definition_resolution;
mod definition_resolution_properties;
mod definition_rule_catalog;
mod definition_sort_catalog;
mod definition_synonyms;
mod definition_syntax_relations;
mod differential_manifest;
mod direct_answer;
mod end_writer;
mod equation_pairs;
mod execute_determinism;
mod execution_digest;
mod execution_digest_corpus;
mod execution_roles;
mod execution_semantics;
mod execution_stack_stops;
mod facade_reexports;
mod facade_watch;
mod frontend_registry_rows;
mod generated_sentence_provenance;
mod guard_outcomes;
mod hook_capabilities;
mod implementation_chosen;
mod implies_variable_identity;
mod initial_configuration;
mod inner_config;
mod inner_parser;
mod inner_programs;
mod inner_rules;
mod kast_json;
mod kast_properties;
mod kast_query;
mod kast_text;
mod kast_walk;
mod kompiled_start;
mod kore_corpus;
mod kore_json;
mod kore_properties;
mod kore_sections;
mod krun_front;
mod lexer;
mod load_cancellation;
mod loaded_definition_stage;
mod loaded_label_parameters;
mod local_function_syntax;
mod match_target_names;
#[cfg(feature = "z3-inference")]
mod measure_ratchet;
mod ml_conditions;
mod ml_predicate_reading;
mod module_to_kore;
mod offered_inertness;
mod offered_mutation;
mod operand_bindings;
mod outer_loader;
mod outer_markdown;
mod outer_parser;
mod owise_binders;
mod partial_order;
mod partial_order_properties;
// Its helper module `tests/support/pattern_results.rs` has the file's own name, as it did when
// the file was a crate root.
#[allow(clippy::module_inception)]
mod pattern_results;
#[cfg(feature = "z3-inference")]
mod phase_timings;
mod poll_budget;
mod priority_collection_candidates;
mod program_start;
mod proof_definition;
#[cfg(feature = "z3-inference")]
mod proof_semantics;
mod provenance_linearity;
mod provenance_manifest;
mod provenance_routes;
mod reference_fixtures;
mod retained_modules;
mod rule_catalog;
mod rule_cell_content;
mod run_coverage;
mod scoped_binders;
#[cfg(feature = "z3-inference")]
mod search_pattern_compilation;
mod search_patterns;
mod semantic_cast_sorts;
mod sentence_typing;
mod short_circuit_readings;
mod simplification_budget;
mod solver_budget_inventory;
mod sort_injections;
mod stack_bounds_list;
mod stack_cases;
mod state_matches;
mod string;
mod structured_definition_conformance;
mod symbolic_definedness;
mod term_to_kore;
mod test_layout;
mod token_admissibility;
#[cfg(feature = "cli")]
mod trace;
mod transition_id_keys;
mod unbound_equations;
mod undefined_step_coverage;
mod unhooked_argument_sort;
mod unobservable_cells;
mod unparse_kore_pattern;
mod unsupported_hook_positions;
mod wasm_ratchet;
mod whole_text;
mod work_budget_contract;
mod z3_acquisition;
