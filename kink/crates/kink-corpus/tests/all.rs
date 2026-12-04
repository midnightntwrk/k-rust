//! kink-corpus's integration tests: one module per file of tests/all/, in one binary
//! (kink/README.md, "One test binary per crate"). `external` stays a binary of its own
//! (kink/.config/kink-tiers.toml, `[separate-tests.kink-corpus]`).

#[path = "all/admission.rs"]
mod admission;
#[path = "all/collections.rs"]
mod collections;
#[path = "all/input.rs"]
mod input;
#[path = "all/manifest.rs"]
mod manifest;
#[path = "all/resolver.rs"]
mod resolver;
#[path = "all/runner.rs"]
mod runner;
#[path = "all/start_readings.rs"]
mod start_readings;
#[path = "all/store.rs"]
mod store;
#[path = "all/summary.rs"]
mod summary;
