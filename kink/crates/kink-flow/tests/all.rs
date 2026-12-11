//! kink-flow's integration tests, built as one test binary, `all`: linking the crate, k-rust and
//! the solver once instead of once per file. Each file of `tests/all/` is a module named as the
//! file, declared below with its `#[path]` (this root owns `tests/`, so a plain `mod` would look
//! for `tests/<name>.rs`). A test's name starts with its file's (`check::kink_tier::...`), and a
//! nextest filter names it `package(kink-flow) & binary(all) & test(...)`. A new `tests/*.rs` is a
//! binary of its own, as `choice_sampling` is, which needs the `choice-sampling` feature.
//!
//! The tests of one file share a process with every other file's under `cargo test`, so a test
//! writes only under a scratch directory its own name and the process id select (each file's
//! `scratch` or fixture helper), and sets no process-wide state.

#[path = "all/flow_support.rs"]
mod flow_support;
#[path = "../../../testdata/k/one_sided_support.rs"]
mod one_sided_support;
#[path = "../../../testdata/k/support.rs"]
mod support;

#[path = "all/admit_compare.rs"]
mod admit_compare;
#[path = "all/answer_records.rs"]
mod answer_records;
#[path = "all/answers_k9.rs"]
mod answers_k9;
#[path = "all/baselines_only.rs"]
mod baselines_only;
#[path = "all/cases.rs"]
mod cases;
#[path = "all/census_runlist.rs"]
mod census_runlist;
#[path = "all/check.rs"]
mod check;
#[path = "all/claim_free.rs"]
mod claim_free;
#[path = "all/claims.rs"]
mod claims;
#[path = "all/collections.rs"]
mod collections;
#[path = "all/compare_explain.rs"]
mod compare_explain;
#[path = "all/compare_fill.rs"]
mod compare_fill;
#[path = "all/compare_stages.rs"]
mod compare_stages;
#[path = "all/compile_workers.rs"]
mod compile_workers;
#[path = "all/corpus_root.rs"]
mod corpus_root;
#[path = "all/coverage.rs"]
mod coverage;
#[path = "all/coverage_argued.rs"]
mod coverage_argued;
#[path = "all/coverage_flips.rs"]
mod coverage_flips;
#[path = "all/coverage_mcdc.rs"]
mod coverage_mcdc;
#[path = "all/cross_cause.rs"]
mod cross_cause;
#[path = "all/declared_ends.rs"]
mod declared_ends;
#[path = "all/deep_rules.rs"]
mod deep_rules;
#[path = "all/determinacy.rs"]
mod determinacy;
#[path = "all/equation_windows.rs"]
mod equation_windows;
#[path = "all/examples.rs"]
mod examples;
#[path = "all/expectations.rs"]
mod expectations;
#[path = "all/findings.rs"]
mod findings;
#[path = "all/front_end.rs"]
mod front_end;
#[path = "all/full.rs"]
mod full;
#[path = "all/fuzz.rs"]
mod fuzz;
#[path = "all/fuzz_coverage.rs"]
mod fuzz_coverage;
#[path = "all/fuzz_parity.rs"]
mod fuzz_parity;
#[path = "all/graph_witness.rs"]
mod graph_witness;
#[path = "all/guide.rs"]
mod guide;
#[path = "all/hook_modules.rs"]
mod hook_modules;
#[path = "all/imp_primes_kill.rs"]
mod imp_primes_kill;
#[path = "all/k_expectations.rs"]
mod k_expectations;
#[path = "all/lock.rs"]
mod lock;
#[path = "all/manifest.rs"]
mod manifest;
#[path = "all/markdown.rs"]
mod markdown;
#[path = "all/memo.rs"]
mod memo;
#[path = "all/modality.rs"]
mod modality;
#[path = "all/mutation.rs"]
mod mutation;
#[path = "all/mutation_identity.rs"]
mod mutation_identity;
#[path = "all/mutation_insert.rs"]
mod mutation_insert;
#[path = "all/observation.rs"]
mod observation;
#[path = "all/observation_list_cell.rs"]
mod observation_list_cell;
#[path = "all/one_sided.rs"]
mod one_sided;
#[path = "all/open_points.rs"]
mod open_points;
#[path = "all/outcomes.rs"]
mod outcomes;
#[path = "all/overload_value.rs"]
mod overload_value;
#[path = "all/plain_one_value.rs"]
mod plain_one_value;
#[path = "all/program_scope.rs"]
mod program_scope;
#[path = "all/prune.rs"]
mod prune;
#[path = "all/query.rs"]
mod query;
#[path = "all/reference.rs"]
mod reference;
#[path = "all/report.rs"]
mod report;
#[path = "all/rule_windows.rs"]
mod rule_windows;
#[path = "all/run_programs.rs"]
mod run_programs;
#[path = "all/search.rs"]
mod search;
#[path = "all/session.rs"]
mod session;
#[path = "all/specification_diagnostics.rs"]
mod specification_diagnostics;
#[path = "all/statuses.rs"]
mod statuses;
#[path = "all/stop.rs"]
mod stop;
#[path = "all/syntax.rs"]
mod syntax;
#[path = "all/syntax_paths.rs"]
mod syntax_paths;
#[path = "all/terminology.rs"]
mod terminology;
#[path = "all/unobservable.rs"]
mod unobservable;
#[path = "all/usability.rs"]
mod usability;
#[path = "all/whole_text.rs"]
mod whole_text;
#[path = "all/work_budget.rs"]
mod work_budget;
