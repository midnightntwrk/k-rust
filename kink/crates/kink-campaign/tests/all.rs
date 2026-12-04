//! kink-campaign's integration tests as one test binary, `all`: each file under `all/` is a
//! module of it, so the crate and its dependencies are linked once rather than once per file.
//! A new top-level `tests/*.rs` file still builds as a binary of its own.

#[path = "../../../testdata/k/one_sided_support.rs"]
mod one_sided_support;
#[path = "../../../testdata/k/step_support.rs"]
mod step_support;
#[path = "../../../testdata/k/support.rs"]
mod support;

#[path = "all/cells.rs"]
mod cells;
#[path = "all/claim_removal.rs"]
mod claim_removal;
#[path = "all/collections.rs"]
mod collections;
#[path = "all/compile_workers.rs"]
mod compile_workers;
#[path = "all/coupled.rs"]
mod coupled;
#[path = "all/coverage.rs"]
mod coverage;
#[path = "all/dedup.rs"]
mod dedup;
#[path = "all/end_to_end.rs"]
mod end_to_end;
#[path = "all/exclusions.rs"]
mod exclusions;
#[path = "all/identity.rs"]
mod identity;
#[path = "all/manifest.rs"]
mod manifest;
#[path = "all/multi_operator.rs"]
mod multi_operator;
#[path = "all/mutant_effect.rs"]
mod mutant_effect;
#[path = "all/observation.rs"]
mod observation;
#[path = "all/one_sided.rs"]
mod one_sided;
#[path = "all/oracles.rs"]
mod oracles;
#[path = "all/plan.rs"]
mod plan;
#[path = "all/relations.rs"]
mod relations;
#[path = "all/replay.rs"]
mod replay;
#[path = "all/report.rs"]
mod report;
#[path = "all/representative_set.rs"]
mod representative_set;
#[path = "all/selection.rs"]
mod selection;
#[path = "all/session.rs"]
mod session;
#[path = "all/shared_prefix.rs"]
mod shared_prefix;
#[path = "all/state_match.rs"]
mod state_match;
#[path = "all/state_set_routes.rs"]
mod state_set_routes;
#[path = "all/status.rs"]
mod status;
#[path = "all/stop.rs"]
mod stop;
#[path = "all/unread_cells.rs"]
mod unread_cells;
#[path = "all/work_budget.rs"]
mod work_budget;
