//! Integration tests of the public API of `k_rust_backend`: one target, so that shared support
//! is never dead code in another target. The modules live under `tests/backend/`.

#[path = "backend/anywhere_matching.rs"]
mod anywhere_matching;
#[path = "backend/bare_rewrite_left_sides.rs"]
mod bare_rewrite_left_sides;
#[path = "backend/blocked_rows.rs"]
mod blocked_rows;
#[path = "backend/collection_item_sorts.rs"]
mod collection_item_sorts;
#[path = "backend/collection_roles.rs"]
mod collection_roles;
#[path = "backend/confluence_budget.rs"]
mod confluence_budget;
#[path = "backend/data_heads.rs"]
mod data_heads;
#[path = "backend/data_terms.rs"]
mod data_terms;
#[path = "backend/deferred_definedness.rs"]
mod deferred_definedness;
#[path = "backend/definedness_classes.rs"]
mod definedness_classes;
#[path = "backend/equation_ties.rs"]
mod equation_ties;
#[path = "backend/evaluation_mode.rs"]
mod evaluation_mode;
#[path = "backend/execution_stack_stops.rs"]
mod execution_stack_stops;
#[path = "backend/exploration_merge.rs"]
mod exploration_merge;
#[path = "backend/finding_names.rs"]
mod finding_names;
#[path = "backend/float_zero_pairs.rs"]
mod float_zero_pairs;
#[path = "backend/framed_collection_owise.rs"]
mod framed_collection_owise;
#[path = "backend/hook_open_points.rs"]
mod hook_open_points;
#[path = "backend/hook_result_sorts.rs"]
mod hook_result_sorts;
#[path = "backend/hookless_literals.rs"]
mod hookless_literals;
#[path = "backend/issue_4114_overload.rs"]
mod issue_4114_overload;
#[path = "backend/json_valid.rs"]
mod json_valid;
#[path = "backend/kequal_value_count.rs"]
mod kequal_value_count;
#[path = "backend/left_side_key.rs"]
mod left_side_key;
#[path = "backend/list_shared_subject_variables.rs"]
mod list_shared_subject_variables;
#[path = "backend/literal_rows.rs"]
mod literal_rows;
#[path = "backend/load_provided_hooks.rs"]
mod load_provided_hooks;
#[path = "backend/load_readings.rs"]
mod load_readings;
#[path = "backend/matching.rs"]
mod matching;
#[path = "backend/mixed_float_formats.rs"]
mod mixed_float_formats;
#[path = "backend/names.rs"]
mod names;
#[path = "backend/nan_sign.rs"]
mod nan_sign;
#[path = "backend/open_points.rs"]
mod open_points;
#[path = "backend/overloaded_list_owise.rs"]
mod overloaded_list_owise;
#[path = "backend/owise_premise.rs"]
mod owise_premise;
#[path = "backend/parametric_collection_elements.rs"]
mod parametric_collection_elements;
#[path = "backend/partial_equation_heads.rs"]
mod partial_equation_heads;
#[path = "backend/plain_heads.rs"]
mod plain_heads;
#[path = "backend/properties.rs"]
mod properties;
#[path = "backend/provided_hooks.rs"]
mod provided_hooks;
#[path = "backend/requires_readings.rs"]
mod requires_readings;
#[path = "backend/rewrite.rs"]
mod rewrite;
#[path = "backend/rule_blocks.rs"]
mod rule_blocks;
#[path = "backend/rule_index.rs"]
mod rule_index;
#[path = "backend/rule_order.rs"]
mod rule_order;
#[path = "backend/search.rs"]
mod search;
#[path = "backend/set_aside_equations.rs"]
mod set_aside_equations;
#[path = "backend/shared_bindings.rs"]
mod shared_bindings;
#[path = "backend/simplify.rs"]
mod simplify;
#[path = "backend/smt_unknowns.rs"]
mod smt_unknowns;
#[path = "backend/stated_symbol_facts.rs"]
mod stated_symbol_facts;
#[path = "backend/step_value_count.rs"]
mod step_value_count;
#[path = "backend/structural_distinctness.rs"]
mod structural_distinctness;
#[path = "backend/stuck_instances.rs"]
mod stuck_instances;
#[path = "backend/subject_key_equalities.rs"]
mod subject_key_equalities;
#[path = "backend/support.rs"]
mod support;
#[path = "backend/tentative_bindings.rs"]
mod tentative_bindings;
#[path = "backend/term_order.rs"]
mod term_order;
#[path = "backend/text_validity.rs"]
mod text_validity;
#[path = "backend/undecided_feasibility.rs"]
mod undecided_feasibility;
#[path = "backend/unhooked_builtin_conditions.rs"]
mod unhooked_builtin_conditions;
#[path = "backend/unification.rs"]
mod unification;
#[path = "backend/unimplemented_partial_hooks.rs"]
mod unimplemented_partial_hooks;
#[path = "backend/unspecified_oracle.rs"]
mod unspecified_oracle;
#[path = "backend/value_contract.rs"]
mod value_contract;
#[path = "backend/variables_api.rs"]
mod variables_api;
#[path = "backend/work_budget.rs"]
mod work_budget;
