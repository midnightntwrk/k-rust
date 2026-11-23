//! `#[k::hook_fn]` in a hooks crate (`fixtures/hook_fn`): every accepted signature describes its
//! entry natively and evaluates through its adapter in a module build, the module build checks
//! for wasm32-unknown-unknown, and every refused signature is refused at its span.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use krs_test_support::{cargo_fixture, check_compile_fixtures, fixture_build_env, fixture_target};

fn manifest() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/hook_fn/Cargo.toml")
}

fn assert_success(what: &str, output: &Output) {
    assert!(
        output.status.success(),
        "{what} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Cargo on the fixture as the wrapper krs generates builds a hooks crate: with
/// `--cfg krs_hook_module`, in a target directory of its own (the cfg changes every crate's
/// fingerprint).
fn module_cargo(subcommand: &str, args: &[&str]) -> Output {
    let manifest = manifest();
    let mut command = Command::new(env!("CARGO"));
    fixture_build_env(&mut command, &fixture_target(&manifest).join("hook-module"));
    command
        .arg(subcommand)
        .args(args)
        .arg("--manifest-path")
        .arg(&manifest)
        .arg("--offline")
        .env("CARGO_TERM_COLOR", "never")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env("RUSTFLAGS", "--cfg krs_hook_module")
        .output()
        .expect("fixture Cargo process starts")
}

#[test]
fn accepted_signatures_describe_their_entries() {
    let manifest = manifest();
    let lint = cargo_fixture(&manifest)
        .args(&["--lib", "--profile", "test", "--", "-D", "warnings"])
        .clippy();
    assert_success("the hooks fixture's lint hygiene", &lint);
    let tests = cargo_fixture(&manifest).args(&["--lib", "--quiet"]).test();
    assert_success("the hooks fixture's descriptor tests", &tests);
}

#[test]
fn accepted_signatures_evaluate_through_their_adapters_in_a_module_build() {
    let tests = module_cargo("test", &["--lib", "--quiet"]);
    assert_success("the hooks fixture's module tests", &tests);
}

#[test]
fn a_module_build_checks_for_wasm32() {
    let check = module_cargo(
        "check",
        &["--lib", "--target", "wasm32-unknown-unknown"],
    );
    assert_success("the hooks fixture's wasm32 module check", &check);
}

#[test]
fn refused_signatures_match_source_directives() {
    for (name, expectation) in check_compile_fixtures(&manifest()) {
        println!("{name}: {expectation}");
    }
}
