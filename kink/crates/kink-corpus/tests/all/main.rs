//! kink-corpus's integration tests: one module per test file of this directory, in one binary
//! (kink/README.md, "One test binary per crate"). `external` stays a binary of its own
//! (kink/.config/kink-tiers.toml, `[separate-tests.kink-corpus]`).

mod admission;
mod collections;
mod input;
mod manifest;
mod resolver;
mod runner;
mod start_readings;
mod store;
mod summary;
