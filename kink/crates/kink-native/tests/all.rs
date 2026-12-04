//! kink-native's integration tests, built as one test binary (`all`) so that a change to the crate
//! links one binary instead of one per file. Each file of `tests/all/` is a module here, its tests
//! named `<file>::<test>`; the shared helpers are declared once below and read as `crate::<name>`.
//! A new top-level `tests/*.rs` file still builds as a binary of its own.

mod cache;
#[path = "../../../testdata/k/passage.rs"]
mod passage;
#[path = "../../../testdata/k/step_support.rs"]
mod step_support;
#[path = "../../../testdata/k/support.rs"]
mod support;

#[path = "all/audit_vi.rs"]
mod audit_vi;
#[path = "all/bridge.rs"]
mod bridge;
#[path = "all/census.rs"]
mod census;
#[path = "all/collections.rs"]
mod collections;
#[path = "all/consistency.rs"]
mod consistency;
#[path = "all/coverage.rs"]
mod coverage;
#[path = "all/data.rs"]
mod data;
#[path = "all/deep_leaf.rs"]
mod deep_leaf;
#[path = "all/exclusion.rs"]
mod exclusion;
#[path = "all/finding_names.rs"]
mod finding_names;
#[path = "all/name_identity.rs"]
mod name_identity;
#[path = "all/representation.rs"]
mod representation;
#[path = "all/result_runs.rs"]
mod result_runs;
#[path = "all/run_facts.rs"]
mod run_facts;
#[path = "all/shared_prefix.rs"]
mod shared_prefix;
#[path = "all/short_circuit_shared.rs"]
mod short_circuit_shared;
#[path = "all/state_matches.rs"]
mod state_matches;
#[path = "all/step_events.rs"]
mod step_events;
#[path = "all/sweep.rs"]
mod sweep;
#[path = "all/symbolic.rs"]
mod symbolic;
#[path = "all/trust_base.rs"]
mod trust_base;
#[path = "all/validator.rs"]
mod validator;
