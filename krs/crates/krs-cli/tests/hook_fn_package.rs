//! The `hook-fn` package (`krs/tests/hook-fn/`) end to end: a semantics whose `total` function
//! `addOne` and `partial` function `half` are computed by its hooks crate's module runs, searches
//! and proves under krs, and `krs check` and `krs parse` accept it; the same semantics over a
//! hooks crate whose module imports a function fails with the hook loader's diagnostic, under
//! `krs run` and `krs check` alike. `krs cases` and `krs compare` run its cases, and an observer
//! of it evaluates a view that applies the package's hooked function on the package's module.
//! `krs kink` judges it with the same module and records the module's identity in `kink.lock`.
//!
//! Each test builds a release wasm32 hook module with the pinned toolchain (rustup's `1.99.0` with
//! the `wasm32-unknown-unknown` target), as `hook_modules.rs` does, so all are ignored by default:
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
use serde_json::{Value, json};

const PACKAGE: &str = "krs-hook-fn";
const SEMANTICS: &str = include_str!("../../../tests/hook-fn/language/src/lib.rs");
/// The hooks crate whose module the loader accepts: `add_one` total, `half` partial.
const HOOKS: &str = include_str!("../../../tests/hook-fn/hooks/src/lib.rs");
/// The hooks crate whose module imports `host_offset` from the module `host`.
const IMPORTING_HOOKS: &str = include_str!("../../../tests/hook-fn/import-hooks/src/lib.rs");

/// The package of the observer [`OBSERVER`].
const OBSERVER_PACKAGE: &str = "krs-hook-fn-observe";

/// An observer of the semantics: its view of the `k` cell applies the semantics' `addOne`, which
/// the semantics' hooks crate computes, so the view has a value only where the observer's backend
/// serves that hook.
const OBSERVER: &str = r"//! A view of the `hook-fn` semantics' `k` cell.

use k::Term;
use k::builtin::{Int, KSequence};

/// `addOne(41)`, whatever the cell holds.
#[k::function(total, internal)]
pub fn Bumped(_cell: Term<KSequence>) -> Term<Int> {
    language::AddOne(41)
}
";

/// The literal of `path`, canonical, as a manifest writes a path.
fn literal(path: &Path) -> String {
    serde_json::to_string(path.canonicalize().unwrap().to_str().unwrap()).unwrap()
}

/// The krs crate's directory, as a manifest names it.
fn krs_literal() -> String {
    literal(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../krs"))
}

/// Writes the semantics package and, beside it, a hooks crate of source `hooks` serving
/// `namespace`; returns the semantics manifest. The manifests name the krs crates by absolute
/// path, so the package builds wherever it is written.
fn materialize(temporary: &Path, hooks: &str, namespace: &str) -> PathBuf {
    write_semantics(temporary, hooks, namespace, "\n[workspace]\n")
}

/// The workspace of the semantics, its hooks crate [`HOOKS`] serving `namespace`, and the
/// observer [`OBSERVER`], which depends on the semantics: returns the semantics manifest.
fn materialize_observed(temporary: &Path, namespace: &str) -> PathBuf {
    let manifest = write_semantics(temporary, HOOKS, namespace, "");
    let observe = temporary.join("observe");
    fs::create_dir_all(observe.join("src")).unwrap();
    fs::write(observe.join("src/lib.rs"), OBSERVER).unwrap();
    fs::write(
        observe.join("Cargo.toml"),
        format!(
            "[package]\nname = \"{OBSERVER_PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\nlanguage = {{ package = \"{PACKAGE}\", path = \"../language\" }}\n\n[package.metadata.krs]\nk-namespace = \"KRS-HOOK-FN-OBSERVE\"\n\n[package.metadata.krs.definitions.main]\n",
            krs_literal()
        ),
    )
    .unwrap();
    fs::write(
        temporary.join("Cargo.toml"),
        "[workspace]\nmembers = [\"hooks\", \"language\", \"observe\"]\nresolver = \"3\"\n",
    )
    .unwrap();
    manifest
}

/// [`materialize`], the semantics manifest ending with `trailer`.
fn write_semantics(temporary: &Path, hooks: &str, namespace: &str, trailer: &str) -> PathBuf {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let krs = krs_literal();
    let krs_hooks = literal(&crates.join("krs-hooks"));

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
    let hooks_literal = literal(&hooks_directory);
    fs::write(
        project.join("Cargo.toml"),
        format!(
            "[package]\nname = \"{PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nkrs = {{ path = {krs} }}\nlanguage_hooks = {{ package = \"language-hooks\", path = {hooks_literal} }}\n\n[package.metadata.krs]\nk-namespace = \"KRS-HOOK-FN\"\nhooks = {{ crate = \"language_hooks\", namespace = \"{namespace}\" }}\n\n[package.metadata.krs.definitions.main]\n{trailer}"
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

/// The application of `addOne` in the rule `inc` of the emitted `definition`, as the K text
/// writes it (`addOne ( … )`, up to its closing parenthesis): the rule is the sentence
/// `rule [inc]:`, the one sentence of the item `inc`, up to the next sentence's `// KRS` line.
#[cfg(feature = "kink")]
fn inc_application(definition: &str) -> &str {
    let begin = definition
        .find("rule [inc]:")
        .unwrap_or_else(|| panic!("no sentence `rule [inc]:`:\n{definition}"));
    let end = definition[begin..]
        .find("// KRS ")
        .map_or(definition.len(), |offset| begin + offset);
    let rule = &definition[begin..end];
    let start = rule
        .find("addOne (")
        .unwrap_or_else(|| panic!("the rule `inc` applies no addOne:\n{rule}"));
    let mut depth = 0_usize;
    for (offset, character) in rule[start..].char_indices() {
        match character {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return &rule[start..=start + offset];
                }
            }
            _ => {}
        }
    }
    panic!("an unbalanced application in the rule `inc`:\n{rule}")
}

/// `krs kink` judges the package with the hook module `krs run` and `krs prove` load, and keys
/// its verdicts by the module's identity:
///
/// - the flow is admitted, which needs the module: without it the definition's project hooks
///   have no provider, and kink compiles no side of the flow;
/// - a mutant of the rule `inc` that applies `addOne` twice is killed by `inc -1` (the module
///   gives 1 where the definition gives 0), and one that halves the result, `half(addOne(n))`,
///   survives it, which it does only because the module computes `half(0)` as 0, the value of
///   `addOne(-1)` (at most other arguments the two differ, or `half` has no value);
/// - `kink.lock` records the identity of the bytes krs built (`Identity::of` the stripped file),
///   which is the identity `krs prove` reports for the module, and `run --locked` confirms it;
/// - a hooks crate edited so its module's bytes change and none of its values on this corpus
///   does makes `run --locked` stale, its only change the module identity of the section's
///   `spec` (`spec.hook_modules`), and every verdict as it was.
///
/// The package serves its own namespace, so its module's wrapper directory is apart from the
/// other tests' in the shared fixture target.
#[cfg(feature = "kink")]
#[test]
#[ignore = "builds a release wasm32 hook module with the pinned toolchain; run by name"]
#[expect(
    clippy::too_many_lines,
    reason = "One corpus end to end: admission, verdicts, the locked identity, and a changed module."
)]
fn krs_kink_judges_the_package_with_its_hook_module_and_records_its_identity() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let package = Package {
        target: target.path(),
        manifest: materialize(temporary.path(), HOOKS, "HOOKFN_KINK"),
    };
    let corpus = package.manifest.with_file_name("kink");
    fs::create_dir_all(corpus.join("cases")).unwrap();
    fs::write(
        corpus.join("FLOW.toml"),
        format!(
            "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n[[program]]\nid = \"inc-minus-one\"\nfile = \"cases/inc-minus-one.prog\"\n"
        ),
    )
    .unwrap();
    fs::write(corpus.join("cases/inc-minus-one.prog"), "inc -1\n").unwrap();

    // The K the mutations patch, which no hook module changes.
    let emitted = package.krs("kink", &["emit"]);
    assert_eq!(emitted.status.code(), Some(0), "{}", stderr(&emitted));
    let definition = fs::read_to_string(corpus.join("definition.k")).unwrap();
    let application = inc_application(&definition);
    let mutation = |id: &str, replace: &str| {
        format!(
            "[[mutation]]\nid = \"{id}\"\nmisunderstanding = \"{id}\"\n\n  [[mutation.edit]]\n  rule = \"inc\"\n  find = {}\n  replace = {}\n\n",
            serde_json::to_string(application).unwrap(),
            serde_json::to_string(replace).unwrap()
        )
    };
    fs::write(
        corpus.join("MUTATIONS.toml"),
        [
            mutation("inc-twice", &format!("addOne ( {application} )")),
            mutation("inc-by-half", &format!("half ( {application} )")),
        ]
        .concat(),
    )
    .unwrap();

    let module_file = target
        .path()
        .join("krs/hook-modules/HOOKFN_KINK/module.wasm");
    let verdicts = |document: &Value| {
        document["mutations"]
            .as_array()
            .unwrap_or_else(|| panic!("{document:#}"))
            .iter()
            .map(|row| {
                (
                    row["id"].as_str().unwrap().to_owned(),
                    row["status"].as_str().unwrap().to_owned(),
                    row["killer"].as_str().map(str::to_owned),
                )
            })
            .collect::<Vec<_>>()
    };
    let expected = [
        ("inc-twice", "killed", Some("inc-minus-one")),
        ("inc-by-half", "survived", None),
    ]
    .map(|(id, status, killer)| (id.to_owned(), status.to_owned(), killer.map(str::to_owned)));
    let recorded = || -> Vec<String> {
        let lock: toml::Table = fs::read_to_string(corpus.join("kink.lock"))
            .unwrap()
            .parse()
            .unwrap();
        lock["run"]["spec"]["hook_modules"]
            .as_array()
            .unwrap_or_else(|| panic!("no [run.spec] hook_modules:\n{lock:#?}"))
            .iter()
            .map(|identity| identity.as_str().unwrap().to_owned())
            .collect()
    };

    // The run writes the section, naming the module it ran with.
    let ran = package.krs("kink", &["run"]);
    assert_ne!(ran.status.code(), Some(2), "{}", stderr(&ran));
    let document = json(&ran);
    assert_eq!(document["spec"]["outcome"], "admitted", "{document:#}");
    assert_eq!(verdicts(&document), expected, "{document:#}");
    assert_eq!(document["lock"]["status"], "created", "{document:#}");
    let module = fs::read(&module_file).unwrap();
    let identity = Identity::of(&module).to_string();
    assert_eq!(recorded(), std::slice::from_ref(&identity));
    // The identity `krs prove` names the module that served a proof's hook by.
    let proven = package.krs("prove", &["--claim", "increments"]);
    assert_eq!(proven.status.code(), Some(0), "{}", stderr(&proven));
    assert!(
        stdout(&proven).contains(&format!("(language-hooks, hook module {identity})")),
        "{}",
        stdout(&proven)
    );

    let locked = json(&package.krs("kink", &["run", "--locked"]));
    assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");

    // The same values on this corpus (`half` of an even number by a shift, not a division),
    // other bytes.
    let hooks = temporary.path().join("hooks/src/lib.rs");
    let shifted = HOOKS.replace("n / 2u32", "n >> 1u32");
    assert_ne!(shifted, HOOKS, "the hooks crate halves by `n / 2u32`");
    fs::write(&hooks, shifted).unwrap();
    let stale = package.krs("kink", &["run", "--locked"]);
    let document = json(&stale);
    let rebuilt = Identity::of(&fs::read(&module_file).unwrap()).to_string();
    assert_ne!(rebuilt, identity, "the edit changed no byte of the module");
    assert_eq!(stale.status.code(), Some(1), "{}", stderr(&stale));
    assert_eq!(document["spec"]["outcome"], "admitted", "{document:#}");
    assert_eq!(verdicts(&document), expected, "{document:#}");
    assert_eq!(document["lock"]["status"], "stale", "{document:#}");
    assert_eq!(
        document["lock"]["changes"],
        serde_json::json!([]),
        "{document:#}"
    );
    let changed = document["lock"]["header_changes"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .map(|change| change["key"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(changed, ["spec.hook_modules"], "{document:#}");
    // `--locked` wrote nothing; a run without it records the module it ran with.
    assert_eq!(recorded(), [identity]);
    let rewritten = json(&package.krs("kink", &["run"]));
    assert_eq!(rewritten["lock"]["status"], "written", "{rewritten:#}");
    assert_eq!(recorded(), [rebuilt]);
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

/// A case of the program `program` named `name`, expecting the run to end stuck with `k` holding
/// `done expected`; `observed` adds the expectation's `views` and `observer`.
fn case(name: &str, program: &str, expected: i64, observed: Option<(&str, &str)>) -> Value {
    let mut expect = json!({
        "halt": "stuck",
        "compare": ["k"],
        "cells": {"k": {"$seq": [{"Done": {"n": expected}}]}},
    });
    if let Some((view, observer)) = observed {
        expect["views"] = json!({"k": view});
        expect["observer"] = json!(observer);
    }
    json!({"name": name, "inputs": {"pgm": {"$text": program}}, "expect": expect})
}

/// The JSON records of `krs cases --output json`, one per line.
fn records(output: &Output) -> Vec<Value> {
    stdout(output)
        .lines()
        .map(|line| {
            serde_json::from_str(line).unwrap_or_else(|error| {
                panic!(
                    "a line is not JSON ({error}): {line}\nstderr:\n{}",
                    stderr(output)
                )
            })
        })
        .collect()
}

/// `krs cases` and `krs compare` run the package's cases on the backend `krs run` loads, which
/// serves the project hooks by the package's module: `inc 41` meets `done 42` through the total
/// hook and `halve 84` through the partial one, an expectation of `done 43` is unmet, and the two
/// runs that reach `done 42` by different hooks compare equal.
///
/// The package serves its own namespace, so its module's wrapper directory is apart from the
/// other tests' in the shared fixture target.
#[test]
#[ignore = "builds a release wasm32 hook module with the pinned toolchain; run by name"]
fn a_package_with_project_hooks_runs_cases_and_compares() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let package = Package {
        target: target.path(),
        manifest: materialize(temporary.path(), HOOKS, "HOOKFN_CASES"),
    };
    let cases = json!({"case": [
        case("inc", "inc 41", 42, None),
        case("halve", "halve 84", 42, None),
        case("inc-unmet", "inc 41", 43, None),
    ]});
    fs::write(
        package.manifest.with_file_name("cases.json"),
        cases.to_string(),
    )
    .unwrap();

    // One case unmet: exit 1.
    let output = package.krs("cases", &["cases.json", "--output", "json", "--jobs", "1"]);
    assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
    let lines = records(&output);
    let verdicts = lines
        .iter()
        .filter(|line| line.get("case").is_some())
        .map(|line| {
            (
                line["case"].as_str().unwrap_or_default().to_owned(),
                line["verdict"].as_str().unwrap_or_default().to_owned(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        verdicts,
        [
            ("cases.json#inc", "met"),
            ("cases.json#halve", "met"),
            ("cases.json#inc-unmet", "unmet"),
        ]
        .map(|(case, verdict)| (case.to_owned(), verdict.to_owned())),
        "{}",
        stderr(&output)
    );
    let summary = &lines.last().unwrap()["summary"];
    assert_eq!(summary["met"], 2, "{summary}");
    assert_eq!(summary["unmet"], 1, "{summary}");

    // Two runs, one through each hook, end alike.
    let equal = package.krs(
        "compare",
        &["cases.json#inc", "cases.json#halve", "--compare", "k"],
    );
    assert_eq!(equal.status.code(), Some(0), "{}", stderr(&equal));
    assert_eq!(stdout(&equal), "krs compare: equal\n", "{}", stderr(&equal));
    // A run against the expectation it does not meet differs.
    let unmet = package.krs(
        "compare",
        &["--expect", "cases.json#inc-unmet", "cases.json#inc"],
    );
    assert_eq!(unmet.status.code(), Some(1), "{}", stderr(&unmet));
}

/// An observer of the package composes its definition, project hooks included, and is loaded
/// with the package's hook module: its view `Bumped` applies `addOne`, so `krs cases` meets an
/// expectation of `done 7` for `inc 41` under the view (both sides view to `addOne(41)`), and
/// `krs compare` finds the ends of `inc 41` and `halve 14` equal under it, unequal without it.
///
/// The package serves its own namespace, so its module's wrapper directory is apart from the
/// other tests' in the shared fixture target.
#[test]
#[ignore = "builds a release wasm32 hook module with the pinned toolchain; run by name"]
fn an_observer_of_a_package_with_project_hooks_serves_them() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    // Canonical, so that the workspace's members and the semantics' absolute path to its hooks
    // crate name one directory.
    let root = temporary.path().canonicalize().unwrap();
    let package = Package {
        target: target.path(),
        manifest: materialize_observed(&root, "HOOKFN_OBSERVE"),
    };
    let observer = format!("{OBSERVER_PACKAGE}:main");

    let cases = json!({"case": [
        case("viewed", "inc 41", 7, Some(("Bumped", &observer))),
    ]});
    fs::write(
        package.manifest.with_file_name("cases.json"),
        cases.to_string(),
    )
    .unwrap();
    let output = package.krs("cases", &["cases.json", "--output", "json"]);
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
    let record = &records(&output)[0];
    assert_eq!(record["verdict"], "met", "{record}");
    assert_eq!(record["views"], json!({"k": "Bumped"}), "{record}");
    assert_eq!(record["observer"], json!(observer), "{record}");

    // The ends of `inc 41` (`done 42`) and `halve 14` (`done 7`).
    for (file, program) in [("forty-two.json", "inc 41"), ("seven.json", "halve 14")] {
        let end = package.krs(
            "run",
            &[
                &package.program(&format!("{file}.prog"), program),
                "--output",
                "end",
            ],
        );
        assert_eq!(end.status.code(), Some(0), "{}", stderr(&end));
        fs::write(package.manifest.with_file_name(file), stdout(&end)).unwrap();
    }
    let raw = package.krs(
        "compare",
        &["forty-two.json", "seven.json", "--compare", "k"],
    );
    assert_eq!(raw.status.code(), Some(1), "{}", stderr(&raw));
    let viewed = package.krs(
        "compare",
        &[
            "forty-two.json",
            "seven.json",
            "--compare",
            "k",
            "--view",
            "k=Bumped",
            "--observer",
            &observer,
        ],
    );
    assert_eq!(viewed.status.code(), Some(0), "{}", stderr(&viewed));
    assert_eq!(
        stdout(&viewed),
        format!("krs compare: equal\n  views: `k` = `Bumped`, in `{observer}`\n")
    );
}
