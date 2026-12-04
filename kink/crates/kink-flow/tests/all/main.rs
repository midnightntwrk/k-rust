//! kink-flow's integration tests, built as one test binary, `all`: linking the crate, k-rust and
//! the solver once instead of once per file. Each file of this directory is a module named as the
//! file, so a test's name starts with its file's (`check::kink_tier::...`), and nextest filters
//! name it `binary(all) & test(...)`. A new file here is declared below; a new `tests/*.rs` is a
//! binary of its own, as `choice_sampling` is, which needs the `choice-sampling` feature.
//!
//! The tests of one file share a process with every other file's under `cargo test`, so a test
//! writes only under a scratch directory its own name and the process id select (each file's
//! `scratch` or fixture helper), and sets no process-wide state.

mod flow_support;
#[path = "../../../../testdata/k/one_sided_support.rs"]
mod one_sided_support;
#[path = "../../../../testdata/k/support.rs"]
mod support;

mod admit_compare;
mod answer_records;
mod answers_k9;
mod baselines_only;
mod cases;
mod census_runlist;
mod check;
mod claim_free;
mod claims;
mod collections;
mod compare_explain;
mod compare_fill;
mod compare_stages;
mod compile_workers;
mod corpus_root;
mod coverage;
mod coverage_argued;
mod coverage_flips;
mod coverage_mcdc;
mod cross_cause;
mod declared_ends;
mod deep_rules;
mod determinacy;
mod equation_windows;
mod examples;
mod expectations;
mod findings;
mod front_end;
mod full;
mod fuzz;
mod fuzz_coverage;
mod fuzz_parity;
mod graph_witness;
mod guide;
mod hook_modules;
mod imp_primes_kill;
mod k_expectations;
mod lock;
mod manifest;
mod markdown;
mod memo;
mod modality;
mod mutation;
mod observation;
mod observation_list_cell;
mod one_sided;
mod open_points;
mod outcomes;
mod overload_value;
mod plain_one_value;
mod prune;
mod query;
mod reference;
mod report;
mod rule_windows;
mod run_programs;
mod search;
mod session;
mod specification_diagnostics;
mod statuses;
mod stop;
mod syntax;
mod syntax_paths;
mod terminology;
mod unobservable;
mod usability;
mod whole_text;
mod work_budget;
