//! kink-patch's integration tests: one module per test file of this directory, in one binary
//! (kink/README.md, "One test binary per crate"). `bubble_cache` stays a binary of its own
//! (kink/.config/kink-tiers.toml, `[separate-tests.kink-patch]`).

#[path = "../../../../testdata/k/passage.rs"]
mod passage;
#[path = "../../../../testdata/k/support.rs"]
mod support;

mod catalogue;
mod claims;
mod codec;
mod definition_patch;
mod fingerprint;
mod grammar;
mod insertion;
mod operator;
mod premise;
mod repo;
mod sampling;
mod selection;
mod semantic_input;
mod strictness;
mod sweep;
mod typing;
mod universe;
