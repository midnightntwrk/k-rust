//! Reachability pruning of unused library and shared helper-module functions in composed KRS
//! definitions (`dependencies`, `helper-modules`, `keep`), and end-to-end `krs kink coverage`
//! verification.
//!
//! An executable definition importing a shared library crate (and declaring sibling shared helper
//! modules via `helper-modules = ["reference"]`) prunes unreachable non-syntax functions from those
//! library surfaces so they do not bloat `definition.k` or generate impossible-to-cover Tier-1
//! obligations or Tier-2 condition flips—while genuinely forgotten local functions in the
//! definition's own modules stay in `definition.k` and surface as open obligations.

#![cfg(feature = "kink")]

use std::fs;
use std::path::Path;
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::Value;

const SHARED_LIB: &str = r#"use k::KResult;
use k::Term;
use k::builtin::Int;

k::sorts! {
    Tag: KResult;
}

#[k::constructors(sort = Tag, result = KResult)]
pub enum TagSyntax {
    #[k::syntax("ok")]
    Ok(),
}

#[k::function(total, internal)]
pub fn TransitiveLib(x: Term<Int>) -> Term<Int> {
    x + 1
}

#[k::function(total, internal)]
pub fn UsedLib(x: Term<Int>) -> Term<Int> {
    TransitiveLib(x)
}

#[k::function(total, internal)]
pub fn DefaultLib() -> Term<Int> {
    10
}

#[k::function(total, internal)]
pub fn UnusedLib(x: Term<Int>) -> Term<Int> {
    if x > 0 { x } else { 0 }
}
"#;

const APP: &str = r#"use k::KResult;
use k::Term;
use k::builtin::{Int, KSequence};

pub mod reference {
    use k::Term;
    use k::builtin::Int;

    #[k::function(total, internal)]
    pub fn UsedRef(x: Term<Int>) -> Term<Int> {
        x + 2
    }

    #[k::function(total, internal)]
    pub fn UnusedRef(x: Term<Int>) -> Term<Int> {
        if x > 10 { 1 } else { 0 }
    }
}

k::sorts! {
    Prog: k::KItem;
}

#[k::constructors(sort = Prog, result = KResult)]
pub enum ProgSyntax {
    #[k::syntax("go ( {n} )")]
    Go { n: Int },
    #[k::syntax("done ( {n} )")]
    Done { n: Int },
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
    #[k::cell(name = "base")]
    pub base: Int,
    #[k::cell(name = "tag")]
    pub tag: shared_lib::Tag,
}

impl Machine {
    #[k::init]
    pub fn init(
        #[k::config_var(name = "PGM", main)] program: Prog,
        #[k::config_var(name = "BASE", default = shared_lib::DefaultLib())] base: Int,
    ) -> Self {
        Self {
            k: k::k![program],
            base,
            tag: shared_lib::TagSyntax::Ok(),
        }
    }
}

/// A genuinely forgotten helper authored in the root module (outside `helper-modules`): must NOT
/// be silently pruned and must surface as an open rule obligation in `krs kink coverage`.
#[k::function(total)]
fn ForgottenLocal(x: Term<Int>) -> Term<Int> {
    x + 99
}

k::rules! {
    for Machine;
    use ProgSyntax::*;

    step: { k: [Go { n }, ..], base } => {
        k: [Done { n: shared_lib::UsedLib(n) + reference::UsedRef(base) }, ..]
    };
}
"#;

const FLOW: &str = r#"[spec]
krs = { package = "app", definition = "main" }

[budget]
time_ms = 600000

[[program]]
id = "p1"
text = "go(3)"
"#;

struct Workspace {
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Workspace {
    fn new(extra_facet_lines: &str) -> Self {
        let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../krs")
            .canonicalize()
            .unwrap();
        let krs = serde_json::to_string(krs.to_str().unwrap()).unwrap();
        let workspace = Self {
            directory: temp_dir(),
            target: shared_fixture_target(),
        };
        workspace.write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"shared_lib\", \"app\"]\nresolver = \"3\"\n",
        );
        workspace.write(
            "shared_lib/Cargo.toml",
            &format!(
                "[package]\nname = \"shared_lib\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
                 [dependencies]\nk = {{ package = \"krs\", path = {krs} }}\n\n\
                 [package.metadata.krs]\nk-namespace = \"ORG-KRS-PRUNE-LIB\"\n\n\
                 [package.metadata.krs.definitions.main]\n"
            ),
        );
        workspace.write("shared_lib/src/lib.rs", SHARED_LIB);
        workspace.write(
            "app/Cargo.toml",
            &format!(
                "[package]\nname = \"app\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
                 [dependencies]\nk = {{ package = \"krs\", path = {krs} }}\nshared_lib = {{ path = \"../shared_lib\" }}\n\n\
                 [package.metadata.krs]\nk-namespace = \"ORG-KRS-PRUNE-APP\"\n\n\
                 [package.metadata.krs.definitions.main]\ndependencies = [\"shared_lib:main\"]\n{extra_facet_lines}"
            ),
        );
        workspace.write("app/src/lib.rs", APP);
        workspace.write("app/kink/FLOW.toml", FLOW);
        workspace
    }

    fn write(&self, relative: &str, contents: &str) {
        let path = self.directory.path().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    fn run_krs(&self, args: &[&str]) -> Output {
        let mut command = krs_command(env!("CARGO_BIN_EXE_krs"));
        command.current_dir(self.directory.path()).args(args);
        fixture_build_env(&mut command, self.target.path());
        command.output().unwrap()
    }
}

#[test]
fn library_and_helper_module_pruning_keeps_local_dead_code_visible_in_kink_coverage() {
    let workspace = Workspace::new("helper-modules = [\"reference\"]\n");
    let emit_dir = workspace.directory.path().join("emitted");
    let emit = workspace.run_krs(&[
        "emit-k",
        "--package",
        "app",
        "--definition",
        "main",
        "--output",
        emit_dir.to_str().unwrap(),
    ]);
    assert_eq!(
        emit.status.code(),
        Some(0),
        "emit-k failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr),
    );
    let definition_k = fs::read_to_string(emit_dir.join("definition.k")).unwrap();

    // Reachable library/helper functions, config_var default callee, shared sort, and local
    // forgotten function are all present in definition.k.
    for expected in [
        "UsedLib",
        "TransitiveLib",
        "DefaultLib",
        "UsedRef",
        "ForgottenLocal",
        "Tag",
    ] {
        assert!(
            definition_k.contains(expected),
            "expected `{expected}` in emitted definition.k:\n{definition_k}"
        );
    }
    // Unreachable functions from dependency crate and `helper-modules = ["reference"]` are pruned.
    for pruned in ["UnusedLib", "UnusedRef"] {
        assert!(
            !definition_k.contains(pruned),
            "expected `{pruned}` to be pruned from definition.k:\n{definition_k}"
        );
    }

    // Run `krs kink coverage` and confirm no open rules or condition flips come from the pruned
    // library/helper functions, while `ForgottenLocal` still surfaces as an open obligation.
    let coverage = workspace.run_krs(&[
        "kink",
        "coverage",
        "--package",
        "app",
        "--definition",
        "main",
        "--corpus",
        "app/kink",
        "--tier",
        "2",
        "--output",
        "json",
    ]);
    assert_eq!(
        coverage.status.code(),
        Some(0),
        "kink coverage failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&coverage.stdout),
        String::from_utf8_lossy(&coverage.stderr),
    );
    let doc: Value = serde_json::from_slice(&coverage.stdout).unwrap();
    let json_text = serde_json::to_string_pretty(&doc).unwrap();
    assert!(
        !json_text.contains("UnusedLib") && !json_text.contains("UnusedRef"),
        "pruned library/helper functions leaked into kink coverage document:\n{json_text}"
    );
    let rules = doc["families"]["rules"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("expected families.rules.items in coverage:\n{json_text}"));
    let forgotten = rules
        .iter()
        .find(|rule| rule.to_string().contains("ForgottenLocal"))
        .unwrap_or_else(|| panic!("expected ForgottenLocal in coverage rules:\n{json_text}"));
    assert_eq!(
        forgotten["status"], "unmatched",
        "expected ForgottenLocal to surface as an open unmatched rule:\n{forgotten:#}"
    );
    let flips = doc["families"]["flips"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("expected families.flips.items in coverage:\n{json_text}"));
    assert!(
        flips.is_empty(),
        "expected zero flips from pruned library/helper functions:\n{flips:#?}"
    );
    // `krs expand` also succeeds cleanly when `helper-modules` prunes a root-package function.
    let expand = workspace.run_krs(&["expand", "--package", "app", "--definition", "main"]);
    assert_eq!(
        expand.status.code(),
        Some(0),
        "krs expand with helper-modules failed:\nstderr:\n{}",
        String::from_utf8_lossy(&expand.stderr),
    );
}

#[test]
fn keep_retains_explicitly_named_library_function_and_refuses_unknown_entries() {
    let workspace = Workspace::new(
        "helper-modules = [\"reference\"]\nkeep = [\"shared_lib::UnusedLib\", \"crate::reference::UnusedRef\"]\n",
    );
    let emit_dir = workspace.directory.path().join("emitted");
    let emit = workspace.run_krs(&[
        "emit-k",
        "--package",
        "app",
        "--definition",
        "main",
        "--output",
        emit_dir.to_str().unwrap(),
    ]);
    assert_eq!(
        emit.status.code(),
        Some(0),
        "emit-k with keep failed:\nstderr:\n{}",
        String::from_utf8_lossy(&emit.stderr),
    );
    let definition_k = fs::read_to_string(emit_dir.join("definition.k")).unwrap();
    assert!(definition_k.contains("UnusedLib"), "{definition_k}");
    assert!(definition_k.contains("UnusedRef"), "{definition_k}");

    // `crate::UnusedRef` is anchored at crate root and must NOT match `crate::reference::UnusedRef`.
    let anchored =
        Workspace::new("helper-modules = [\"reference\"]\nkeep = [\"crate::UnusedRef\"]\n");
    let anchored_dir = anchored.directory.path().join("emitted");
    let anchored_out = anchored.run_krs(&[
        "emit-k",
        "--package",
        "app",
        "--definition",
        "main",
        "--output",
        anchored_dir.to_str().unwrap(),
    ]);
    assert_ne!(anchored_out.status.code(), Some(0));

    // Unknown `keep` entry is refused cleanly.
    let bad = Workspace::new("keep = [\"shared_lib::DoesNotExist\"]\n");
    let bad_dir = bad.directory.path().join("emitted");
    let output = bad.run_krs(&[
        "emit-k",
        "--package",
        "app",
        "--definition",
        "main",
        "--output",
        bad_dir.to_str().unwrap(),
    ]);
    assert_ne!(output.status.code(), Some(0));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("DoesNotExist"),
        "expected error naming unknown keep entry:\n{stderr}"
    );

    // Invalid `helper-modules` with leading `crate::` is refused at planning.
    let bad_mod = Workspace::new("helper-modules = [\"crate::reference\"]\n");
    let bad_mod_dir = bad_mod.directory.path().join("emitted");
    let output = bad_mod.run_krs(&[
        "emit-k",
        "--package",
        "app",
        "--definition",
        "main",
        "--output",
        bad_mod_dir.to_str().unwrap(),
    ]);
    assert_ne!(output.status.code(), Some(0));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("helper-modules"),
        "expected planning refusal naming helper-modules:\n{stderr}"
    );
}
