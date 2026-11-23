//! `krs run` of a package with a project hook (`hook = my_hooks::f`), end to end: krs builds the
//! package's hooks crate into its hook module, the compiled stage carries the module, the
//! backend evaluates the hook through it, and the stage cache keys the stage by the module's
//! identity.
//!
//! The test builds a release wasm32 module with the pinned toolchain (rustup's `1.99.0` with the
//! `wasm32-unknown-unknown` target), so it is ignored by default:
//!
//! ```sh
//! with-z3-static-5.3.3 cargo +stable test -p krs-cli --no-default-features \
//!   --features z3-inference,kink --test hook_modules -- --ignored --nocapture
//! ```
//!
//! It needs the native frontend to admit the package's hook namespace (HM-33b). Until then the
//! frontend warns (`UnadmittedHookNamespace`) and compiles the production as an unhooked
//! function, so the KORE names no hook for the loaded module to serve: the run succeeds with
//! `addOne(41)` unevaluated, and the test fails at its first result assertion.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};
use serde_json::Value;

const PACKAGE: &str = "krs-cli-hook-module-fixture";

/// The semantics: `addOne(41)` in `<k>`, whose function the hooks crate computes.
const SEMANTICS: &str = r#"
use krs::builtin::{Int, KSequence};
use krs::Term;

/// One more than `n`, computed by the package's hook module.
#[krs::function(total, sort = Int, syntax = "addOne({n})", hook = language_hooks::add_one)]
pub struct AddOne {
    pub n: Term<Int>,
}

#[krs::configuration]
pub struct Machine {
    #[krs::cell]
    pub k: KSequence,
}

impl Machine {
    #[krs::init]
    pub fn init() -> Self {
        Self { k: krs::k![AddOne(41)] }
    }
}
"#;

/// The hooks crate's source, its one entry adding `step` to its argument.
fn hooks_source(step: u32) -> String {
    format!(
        "//! The fixture's hooks crate.\n\n\
         use num_bigint::BigInt;\n\n\
         /// `n` plus {step}.\n\
         #[k::hook_fn]\n\
         pub fn add_one(n: &BigInt) -> BigInt {{\n    \
             n + {step}u32\n\
         }}\n"
    )
}

/// Writes the semantics package and, beside it, its hooks crate; returns the semantics manifest
/// and the hooks crate's `src/lib.rs`.
fn materialize(temporary: &Path) -> (PathBuf, PathBuf) {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let literal = |path: PathBuf| {
        serde_json::to_string(path.canonicalize().unwrap().to_str().unwrap()).unwrap()
    };
    let krs = literal(crates.join("krs"));
    let krs_hooks = literal(crates.join("krs-hooks"));

    let hooks = temporary.join("hooks");
    fs::create_dir_all(hooks.join("src")).unwrap();
    fs::write(
        hooks.join("Cargo.toml"),
        format!(
            "[package]\nname = \"language-hooks\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs-hooks\", path = {krs_hooks} }}\nnum-bigint = \"0.4\"\n"
        ),
    )
    .unwrap();
    let hooks_lib = hooks.join("src/lib.rs");
    fs::write(&hooks_lib, hooks_source(1)).unwrap();

    let project = temporary.join("language");
    fs::create_dir_all(project.join("src")).unwrap();
    fs::write(project.join("src/lib.rs"), SEMANTICS).unwrap();
    let hooks_literal = literal(hooks);
    fs::write(
        project.join("Cargo.toml"),
        format!(
            "[package]\nname = \"{PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nkrs = {{ path = {krs} }}\nlanguage_hooks = {{ package = \"language-hooks\", path = {hooks_literal} }}\n\n[package.metadata.krs]\nk-namespace = \"ORG-KRS-CLI-HOOK-MODULE\"\nhooks = {{ crate = \"language_hooks\", namespace = \"LANGHOOKS\" }}\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\n"
        ),
    )
    .unwrap();
    (project.join("Cargo.toml"), hooks_lib)
}

/// `krs run --output kast` against the private stage cache `cache`: its output and whether the
/// stage was restored.
fn run(target: &Path, manifest: &Path, cache: &Path, counters: &Path) -> (Output, u64) {
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    process
        .env("KRS_STAGE_CACHE_DIR", cache)
        .env_remove("KRS_NO_REUSE")
        .current_dir(manifest.parent().unwrap())
        .arg("run")
        .arg("--manifest-path")
        .arg(manifest)
        .args(["--package", PACKAGE, "--definition", "main", "--counters"])
        .arg(counters)
        .args(["--output", "kast"]);
    let output = process.output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let document: Value = serde_json::from_slice(&fs::read(counters).unwrap()).unwrap();
    let reused = document["counters"]["stage.reused"].as_u64().unwrap();
    (output, reused)
}

fn stage_entries(cache: &Path) -> usize {
    let Ok(shards) = fs::read_dir(cache.join("entries")) else {
        return 0;
    };
    shards
        .map(|shard| fs::read_dir(shard.unwrap().path()).unwrap().count())
        .sum()
}

fn result(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// The run evaluates `addOne(41)` through the module (42); a warm run restores the stage, which
/// carries the module, with the same result; a changed hook body is another module, so another
/// stage entry, and the run evaluates the new body (43).
#[test]
#[ignore = "builds a release wasm32 hook module with the pinned toolchain, and needs HM-33b's admission; run by name"]
fn krs_run_evaluates_a_project_hook_through_its_module() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let (manifest, hooks_lib) = materialize(temporary.path());
    let cache = temporary.path().join("stage-cache");
    let counters = temporary.path().join("counters.json");

    let (cold, reused) = run(target.path(), &manifest, &cache, &counters);
    assert_eq!(reused, 0);
    assert!(
        result(&cold).contains(r#"#token("42","Int")"#),
        "{}",
        result(&cold)
    );
    assert!(!result(&cold).contains("addOne"), "{}", result(&cold));
    assert_eq!(stage_entries(&cache), 1);

    let (warm, reused) = run(target.path(), &manifest, &cache, &counters);
    assert_eq!(reused, 1);
    assert_eq!(warm.stdout, cold.stdout);

    fs::write(&hooks_lib, hooks_source(2)).unwrap();
    let (changed, reused) = run(target.path(), &manifest, &cache, &counters);
    assert_eq!(reused, 0, "a changed hook body is another stage");
    assert!(
        result(&changed).contains(r#"#token("43","Int")"#),
        "{}",
        result(&changed)
    );
    assert_eq!(stage_entries(&cache), 2);
}
