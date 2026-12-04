//! kink-patch's integration tests: one module per file of tests/all/, in one binary
//! (kink/README.md, "One test binary per crate"). `bubble_cache` stays a binary of its own
//! (kink/.config/kink-tiers.toml, `[separate-tests.kink-patch]`).

#[path = "../../../testdata/k/passage.rs"]
mod passage;
#[path = "../../../testdata/k/support.rs"]
mod support;

#[path = "all/catalogue.rs"]
mod catalogue;
#[path = "all/claims.rs"]
mod claims;
#[path = "all/codec.rs"]
mod codec;
#[path = "all/definition_patch.rs"]
mod definition_patch;
#[path = "all/fingerprint.rs"]
mod fingerprint;
#[path = "all/grammar.rs"]
mod grammar;
#[path = "all/insertion.rs"]
mod insertion;
#[path = "all/operator.rs"]
mod operator;
#[path = "all/premise.rs"]
mod premise;
#[path = "all/repo.rs"]
mod repo;
#[path = "all/sampling.rs"]
mod sampling;
#[path = "all/selection.rs"]
mod selection;
#[path = "all/semantic_input.rs"]
mod semantic_input;
#[path = "all/strictness.rs"]
mod strictness;
#[path = "all/sweep.rs"]
mod sweep;
#[path = "all/typing.rs"]
mod typing;
#[path = "all/universe.rs"]
mod universe;
