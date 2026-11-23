//! The `hook-fn` package (`krs/tests/hook-fn/`) end to end: a semantics whose `total` function
//! `addOne` and `partial` function `half` are computed by its hooks crate's module runs, searches
//! and proves under krs, and `krs check` and `krs parse` accept it; the same semantics over a
//! hooks crate whose module imports a function fails with the hook loader's diagnostic, under
//! `krs run` and `krs check` alike.
//!
//! Each test builds a release wasm32 hook module with the pinned toolchain (rustup's `1.99.0` with
//! the `wasm32-unknown-unknown` target), as `hook_modules.rs` does, so both are ignored by default:
//!
//! ```sh
//! with-z3-static-5.3.3 cargo +stable test -p krs-cli --no-default-features \
//!   --features z3-inference,kink --test hook_fn_package -- --ignored --nocapture
//! ```

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use k_rust_hook_validate::{Identity, Limits, Refusal};
use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};
use serde_json::Value;

const PACKAGE: &str = "krs-hook-fn";
const SEMANTICS: &str = include_str!("../../../tests/hook-fn/language/src/lib.rs");
/// The hooks crate whose module the loader accepts: `add_one` total, `half` partial.
const HOOKS: &str = include_str!("../../../tests/hook-fn/hooks/src/lib.rs");
/// The hooks crate whose module imports `host_offset` from the module `host`.
const IMPORTING_HOOKS: &str = include_str!("../../../tests/hook-fn/import-hooks/src/lib.rs");

/// Writes the semantics package and, beside it, a hooks crate of source `hooks` serving
/// `namespace`; returns the semantics manifest. The manifests name the krs crates by absolute
/// path, so the package builds wherever it is written.
fn materialize(temporary: &Path, hooks: &str, namespace: &str) -> PathBuf {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let literal = |path: PathBuf| {
        serde_json::to_string(path.canonicalize().unwrap().to_str().unwrap()).unwrap()
    };
    let krs = literal(crates.join("krs"));
    let krs_hooks = literal(crates.join("krs-hooks"));

    let hooks_directory = temporary.join("hooks");
    fs::create_dir_all(hooks_directory.join("src")).unwrap();
    fs::write(
        hooks_directory.join("Cargo.toml"),
        format!(
            "[package]\nname = \"language-hooks\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs-hooks\", path = {krs_hooks} }}\nnum-bigint = \"0.4\"\n\n[lints.rust]\nunexpected_cfgs = {{ level = \"warn\", check-cfg = ['cfg(krs_hook_module)'] }}\n"
        ),
    )
    .unwrap();
    fs::write(hooks_directory.join("src/lib.rs"), hooks).unwrap();

    let project = temporary.join("language");
    fs::create_dir_all(project.join("src")).unwrap();
    fs::write(project.join("src/lib.rs"), SEMANTICS).unwrap();
    let hooks_literal = literal(hooks_directory);
    fs::write(
        project.join("Cargo.toml"),
        format!(
            "[package]\nname = \"{PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nkrs = {{ path = {krs} }}\nlanguage_hooks = {{ package = \"language-hooks\", path = {hooks_literal} }}\n\n[package.metadata.krs]\nk-namespace = \"KRS-HOOK-FN\"\nhooks = {{ crate = \"language_hooks\", namespace = \"{namespace}\" }}\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\n"
        ),
    )
    .unwrap();
    project.join("Cargo.toml")
}

/// The package at `manifest`, its commands run in the fixture target `target` with a private
/// stage cache.
struct Package<'a> {
    target: &'a Path,
    manifest: PathBuf,
}

impl Package<'_> {
    /// `krs VERB` on the package's `main` definition.
    fn krs(&self, verb: &str, arguments: &[&str]) -> Output {
        let directory = self.manifest.parent().unwrap();
        let mut process = krs_command!();
        fixture_build_env(&mut process, self.target);
        process
            .env("KRS_STAGE_CACHE_DIR", directory.join("stage-cache"))
            .env("NO_COLOR", "1")
            .current_dir(directory)
            .arg(verb)
            .arg("--manifest-path")
            .arg(&self.manifest)
            .args(["--package", PACKAGE, "--definition", "main"])
            .args(arguments);
        process.output().unwrap()
    }

    /// Writes the program `text` beside the manifest; returns its path.
    fn program(&self, name: &str, text: &str) -> String {
        let path = self.manifest.with_file_name(name);
        fs::write(&path, format!("{text}\n")).unwrap();
        path.to_str().unwrap().to_owned()
    }
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn json(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "stdout is not JSON ({error}):\n{}\nstderr:\n{}",
            stdout(output),
            stderr(output)
        )
    })
}

/// The `<k>` cell holding `item`, as the default output prints a state.
fn state(item: &str) -> String {
    format!("<k>\n  {item} ~> .K\n</k>\n")
}

/// The states a search printed, in order: its standard output split after each `</k>`.
fn solutions(output: &Output) -> Vec<String> {
    stdout(output)
        .split_inclusive("</k>\n")
        .map(str::to_owned)
        .collect()
}

/// `addOne` evaluates in a run; `half` evaluates where it has a value, and where it has none the
/// run is undefined before the step that would hold it. A search reaches the state of each rule
/// whose result has a value, and none of the rule whose result applies `half` to an odd number.
/// A proof steps through both hooks, and a claim holds or fails by `half`'s definedness.
#[test]
#[ignore = "builds a release wasm32 hook module with the pinned toolchain; run by name"]
fn a_package_with_a_total_and_a_partial_hook_runs_searches_and_proves() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let package = Package {
        target: target.path(),
        manifest: materialize(temporary.path(), HOOKS, "HOOKFN"),
    };

    // The total hook.
    let inc = package.krs("run", &[&package.program("inc.prog", "inc 41")]);
    assert_eq!(inc.status.code(), Some(0), "{}", stderr(&inc));
    assert_eq!(stdout(&inc), state("done 42"));
    assert!(
        stderr(&inc).ends_with("krs run: stuck after 1 step; <k> starts with `done 42`\n"),
        "{}",
        stderr(&inc)
    );

    // The partial hook where it has a value.
    let even = package.krs("run", &[&package.program("even.prog", "halve 8")]);
    assert_eq!(even.status.code(), Some(0), "{}", stderr(&even));
    assert_eq!(stdout(&even), state("done 4"));
    assert!(
        stderr(&even).ends_with("krs run: stuck after 1 step; <k> starts with `done 4`\n"),
        "{}",
        stderr(&even)
    );

    // The partial hook where it has none: `half(7)` is `\bottom`, so the `halve` step reaches no
    // state, and the run ends undefined at the last state that has a value.
    let odd = package.program("odd.prog", "halve 7");
    let undefined = package.krs("run", &[&odd]);
    assert_eq!(undefined.status.code(), Some(0), "{}", stderr(&undefined));
    assert_eq!(stdout(&undefined), state("halve 7"));
    assert!(
        stderr(&undefined)
            .ends_with("krs run: undefined after 0 steps; <k> starts with `halve 7`\n"),
        "{}",
        stderr(&undefined)
    );
    let report = json(&package.krs("run", &[&odd, "--output", "json"]));
    assert_eq!(report["run"]["halt"], "undefined", "{report:#}");
    assert_eq!(report["run"]["steps"], 0, "{report:#}");

    // Both rules from `either 40` reach a state. A search's final states are a set, so they are
    // compared sorted, not in the order printed.
    let both = package.krs("search", &[&package.program("both.prog", "either 40")]);
    assert_eq!(both.status.code(), Some(0), "{}", stderr(&both));
    let mut reached = solutions(&both);
    reached.sort();
    assert_eq!(reached, [state("done 20"), state("done 41")]);
    assert!(
        stderr(&both)
            .ends_with("solution 1: depth 1\nsolution 2: depth 1\nkrs search: 2 solutions\n"),
        "{}",
        stderr(&both)
    );

    // From `either 41`, `either_halve`'s result applies `half` to an odd number: no state.
    let one = package.krs("search", &[&package.program("one.prog", "either 41")]);
    assert_eq!(one.status.code(), Some(0), "{}", stderr(&one));
    assert_eq!(solutions(&one), [state("done 42")]);
    assert!(
        stderr(&one).ends_with("solution 1: depth 1\nkrs search: 1 solution\n"),
        "{}",
        stderr(&one)
    );

    // Every claim, one disproved: exit 1.
    let prove = package.krs("prove", &["--output", "json"]);
    assert_eq!(prove.status.code(), Some(1), "{}", stderr(&prove));
    let reports = json(&prove);
    let mut verdicts = reports["prove"]
        .as_array()
        .unwrap_or_else(|| panic!("{reports:#}"))
        .iter()
        .map(|report| {
            (
                report["claim"].as_str().unwrap().to_owned(),
                report["verdict"].as_str().unwrap().to_owned(),
            )
        })
        .collect::<Vec<_>>();
    verdicts.sort();
    assert_eq!(
        verdicts,
        [
            ("KRS-HOOK-FN-SPEC.branches", "disproved"),
            ("KRS-HOOK-FN-SPEC.halves", "proven"),
            ("KRS-HOOK-FN-SPEC.increments", "proven"),
            ("KRS-HOOK-FN-SPEC.prunes", "proven"),
        ]
        .map(|(claim, verdict)| (claim.to_owned(), verdict.to_owned()))
    );

    // A claim of one defined path, printed, with the provided hook its proof evaluated and the
    // module that served it, named by the identity of the bytes krs built (HM-40b).
    let proven = package.krs("prove", &["--claim", "increments"]);
    assert_eq!(proven.status.code(), Some(0), "{}", stderr(&proven));
    let module = fs::read(target.path().join("krs/hook-modules/HOOKFN/module.wasm")).unwrap();
    assert_eq!(
        stdout(&proven),
        format!(
            "KRS-HOOK-FN-SPEC.increments: proven\n  evaluated provided hook HOOKFN.add_one \
             (language-hooks, hook module {})\n",
            Identity::of(&module)
        )
    );
}

/// `krs check` judges the definition load of `krs run`, `search` and `prove`, which serves the
/// project hooks by the package's module: it builds the module as they do, and passes. The
/// `native-llvm` route cannot run a project hook, which is that route's limit, so the check judges
/// the `native-rust` route and warns. `krs parse` loads the same backend to read a program.
///
/// The package serves its own namespace, so its module's wrapper directory is apart from the
/// other tests' in the shared fixture target.
#[test]
#[ignore = "builds a release wasm32 hook module with the pinned toolchain; run by name"]
fn a_package_with_project_hooks_is_checked_and_parsed_with_its_hook_module() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let package = Package {
        target: target.path(),
        manifest: materialize(temporary.path(), HOOKS, "HOOKFN_CHECK"),
    };

    let check = package.krs("check", &[]);
    assert_eq!(check.status.code(), Some(0), "{}", stderr(&check));
    assert!(
        stdout(&check).starts_with("KRS check passed: "),
        "{}",
        stdout(&check)
    );
    assert!(
        target
            .path()
            .join("krs/hook-modules/HOOKFN_CHECK/module.wasm")
            .is_file(),
        "krs check built no hook module"
    );

    let parse = package.krs("parse", &[&package.program("inc.prog", "inc 41")]);
    assert_eq!(parse.status.code(), Some(0), "{}", stderr(&parse));
    assert!(!stdout(&parse).is_empty(), "{}", stderr(&parse));
}

/// The module of a hooks crate that calls a function of its host imports that function; the
/// loader refuses it, and `krs run` fails with the loader's diagnostic: the module's namespace,
/// its identity (the SHA-256 of the bytes krs built), and the validator's refusal of those bytes.
/// `krs check`, which loads the definition as `krs run` does, fails with the same diagnostic.
#[test]
#[ignore = "builds a release wasm32 hook module with the pinned toolchain; run by name"]
fn a_hook_module_that_imports_a_function_is_refused_with_the_loaders_diagnostic() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let package = Package {
        target: target.path(),
        manifest: materialize(temporary.path(), IMPORTING_HOOKS, "HOOKFN_IMPORT"),
    };

    let run = package.krs("run", &[&package.program("inc.prog", "inc 41")]);
    assert_eq!(run.status.code(), Some(2), "{}", stderr(&run));
    assert_eq!(stdout(&run), "");

    // The stripped module krs built and handed to the loader.
    let module = fs::read(
        target
            .path()
            .join("krs/hook-modules/HOOKFN_IMPORT/module.wasm"),
    )
    .unwrap();
    let Err(refusal) = k_rust_hook_validate::validate(
        &module,
        &Limits {
            memory_cap_bytes: 1 << 32,
        },
    ) else {
        panic!("the validator accepts the importing module");
    };
    let Refusal::Import {
        module: from, name, ..
    } = &refusal
    else {
        panic!("expected an import refusal, got {refusal:?}");
    };
    assert_eq!((from.as_str(), name.as_str()), ("host", "host_offset"));

    let printed = stderr(&run);
    let diagnostic = printed
        .lines()
        .find(|line| line.starts_with("error["))
        .unwrap_or_else(|| panic!("no error:\n{printed}"));
    assert_eq!(
        diagnostic,
        format!(
            "error[krs::exec::backend]: the hook module of the namespace `HOOKFN_IMPORT` ({}) is refused: the module is refused: {refusal}",
            Identity::of(&module)
        )
    );
    assert!(
        diagnostic.contains(r#"the module imports "host" "host_offset" (at offset 0x"#)
            && diagnostic.ends_with("); a hook module imports nothing"),
        "{diagnostic}"
    );

    // `krs check` executes nothing: a failure other than a usage error exits 1
    // (`CommandError::exit_code`), where `krs run`'s refused load exits 2.
    let check = package.krs("check", &[]);
    assert_eq!(check.status.code(), Some(1), "{}", stderr(&check));
    let printed = stderr(&check);
    assert_eq!(
        printed.lines().find(|line| line.starts_with("error[")),
        Some(diagnostic),
        "{printed}"
    );
}
