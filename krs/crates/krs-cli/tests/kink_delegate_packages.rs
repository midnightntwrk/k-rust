//! Layered-spec coverage delegation (`[coverage] delegate_packages`) in multi-package KRS
//! definitions, plus its interactions with reachable assumptions (`kink.lock` `[coverage.assumed_totals]`)
//! and compact `--output summary-json`.

#![cfg(feature = "kink")]

use std::fs;
use std::path::Path;
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::{Value, json};

const BASE_LANG: &str = r#"use k::builtin::{Int, int};
use k::{KResult, Term};

k::sorts! {
    Exp;
    Value: Exp + KResult;
    impl Value for Int;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum BaseExp {
    #[k::syntax("add ( {lhs} , {rhs} )")]
    #[k::strict]
    Add { lhs: Exp, rhs: Exp },
    #[k::syntax("base_only ( {n} )")]
    BaseOnly { n: Int },
    #[k::syntax("wrap ( {e} )")]
    Wrap { e: Exp },
    #[k::syntax("decode ( {op} )")]
    DecodeOp { op: Int },
}

#[k::function(total, internal, assumed = "base assumed totality")]
pub fn BaseAssumed(x: Term<Int>) -> Term<Int> {
    10 / x
}

#[k::function(total, internal)]
pub fn Eval(e: Term<Exp>) -> Term<Int>;

k::equations! {
    for Eval;
    use BaseExp::*;

    #[k::requires(n > 0)]
    eval_base_pos: BaseOnly { n } => n;
    #[k::requires(!(n > 0))]
    eval_base_nonpos: BaseOnly { n } => 0;
    #[k::equation(owise)]
    eval_base_other: _ => 0;
}

#[k::function(total, internal)]
pub fn BaseBits(op: Term<Int>) -> Term<Int>;

k::equations! {
    for BaseBits;

    base_bits_arm: k::bits!("01 rr") => r;
    #[k::equation(owise)]
    base_bits_other: _ => 0;
}

k::rules! {
    for Exp;
    use BaseExp::*;

    base_add: Add { lhs, rhs } => int::add(lhs, rhs) where lhs: Int, rhs: Int;
    base_unwrap: Wrap { e } => int::add(Eval(e), BaseAssumed(1));
    base_decode: DecodeOp { op } => BaseBits(op);
}
"#;

const EXT_LANG: &str = r#"use base_lang::Exp;
use k::builtin::{Int, KSequence};
use k::KResult;

#[k::constructors(sort = base_lang::Exp, result = KResult)]
pub enum ExtExp {
    #[k::syntax("ext_val ( {n} )")]
    ExtVal { n: Int },
    #[k::syntax("ext_via_base ( {n} )")]
    ExtViaBase { n: Int },
}

k::equations! {
    for base_lang::Eval;
    use ExtExp::*;

    #[k::requires(n > 0)]
    eval_ext_pos: ExtVal { n } => n + 1;
    #[k::requires(!(n > 0))]
    eval_ext_nonpos: ExtVal { n } => 0;
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Exp) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;

fn flow_toml(coverage_section: &str) -> String {
    format!(
        "[spec]\nkrs = {{ package = \"ext_lang\", definition = \"main\" }}\n\n\
         [budget]\ntime_ms = 600000\n\n\
         {coverage_section}\n\
         [[program]]\nid = \"ext_pos\"\ntext = \"wrap(ext_val(5))\"\n\n\
         [[program]]\nid = \"ext_zero\"\ntext = \"wrap(ext_val(0))\"\n\n\
         [[program]]\nid = \"ext_via_base\"\ntext = \"wrap(ext_via_base(1))\"\n"
    )
}

struct Workspace {
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Workspace {
    fn new(coverage_section: &str) -> Self {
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
            "[workspace]\nmembers = [\"base_lang\", \"ext_lang\"]\nresolver = \"3\"\n",
        );
        workspace.write(
            "base_lang/Cargo.toml",
            &format!(
                "[package]\nname = \"base_lang\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
                 [dependencies]\nk = {{ package = \"krs\", path = {krs} }}\n\n\
                 [package.metadata.krs]\nk-namespace = \"ORG-KRS-DELEGATE-BASE\"\n\n\
                 [package.metadata.krs.definitions.main]\n"
            ),
        );
        workspace.write("base_lang/src/lib.rs", BASE_LANG);
        workspace.write(
            "ext_lang/Cargo.toml",
            &format!(
                "[package]\nname = \"ext_lang\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
                 [dependencies]\nk = {{ package = \"krs\", path = {krs} }}\n\
                 base_lang = {{ path = \"../base_lang\" }}\n\n\
                 [package.metadata.krs]\nk-namespace = \"ORG-KRS-DELEGATE-EXT\"\n\n\
                 [package.metadata.krs.definitions.main]\ndependencies = [\"base_lang:main\"]\n"
            ),
        );
        workspace.write("ext_lang/src/lib.rs", EXT_LANG);
        workspace.write("ext_lang/kink/FLOW.toml", &flow_toml(coverage_section));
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
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end multi-package coverage, delegation, lock, and summary-json integration test"
)]
fn delegate_packages_scopes_dependency_obligations_preserves_extensions_and_assumptions() {
    let workspace = Workspace::new("[coverage]\ndelegate_packages = [\"base_lang\"]\n");
    let output = workspace.run_krs(&[
        "kink",
        "coverage",
        "--package",
        "ext_lang",
        "--definition",
        "main",
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "coverage failed (status {:?})\nstdout:\n{stdout}\nstderr:\n{stderr}",
        output.status.code()
    );
    let doc: Value = serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!("invalid JSON: {e}\nstdout:\n{stdout}\nstderr:\n{stderr}")
    });

    // 1. Rules & heating items: base_lang sentences (including strict heating items) are
    // `delegated-dependency`; ext_lang's extension equations on `base_lang::Eval` stay in scope!
    assert_eq!(doc["settings"]["delegate_packages"], json!(["base_lang"]));
    let rules = doc["families"]["rules"]["items"].as_array().unwrap();
    assert_eq!(doc["families"]["rules"]["obligations"], 2, "{doc:#}");
    assert_eq!(doc["families"]["rules"]["covered"], 2, "{doc:#}");
    assert!(
        doc["families"]["rules"]["counts"]["delegated_dependency"]
            .as_u64()
            .unwrap_or(0)
            >= 10,
        "expected base_lang rules + strict heating items to be delegated: {rules:#?}"
    );
    let mut saw_delegated_heating = false;
    let mut own_rule_ids = Vec::new();
    for item in rules {
        let pkg = item["krs"]["package"].as_str();
        if pkg == Some("base_lang") {
            assert_eq!(item["status"], "delegated-dependency", "{item:#}");
            assert_eq!(item["obligation"], false, "{item:#}");
            if item["kind"] == "heating" {
                saw_delegated_heating = true;
            }
        } else if pkg == Some("ext_lang") {
            assert_eq!(item["status"], "fired", "{item:#}");
            assert_eq!(item["obligation"], true, "{item:#}");
            own_rule_ids.push(item["id"].as_str().unwrap().to_owned());
        }
    }
    assert!(
        saw_delegated_heating,
        "expected base_lang::BaseExp::Add strict heating items tagged with package base_lang"
    );
    own_rule_ids.sort();
    assert_eq!(
        own_rule_ids,
        vec!["rule:crate::eval_ext_nonpos", "rule:crate::eval_ext_pos"]
    );

    // 2. Syntax: production-level scoping keeps ext_lang's constructors on base_lang::Exp, drops
    // base_lang's constructors, generates ZERO field-value obligations from base_lang's k::bits!,
    // and credits `ExtViaBase` as `reached` even though only delegated base_lang rules touch it.
    let syntax_items = doc["families"]["syntax"]["items"].as_array().unwrap();
    let mut syntax_ids: Vec<&str> = syntax_items
        .iter()
        .map(|item| item["id"].as_str().unwrap())
        .collect();
    syntax_ids.sort_unstable();
    assert_eq!(
        syntax_ids,
        vec![
            "syntax:crate::ExtExp::ExtVal",
            "syntax:crate::ExtExp::ExtViaBase",
        ],
        "expected only ext_lang constructors and zero base_lang field-value items: {syntax_items:#?}"
    );
    for item in syntax_items {
        assert_eq!(item["kind"], "production", "{item:#}");
        assert_eq!(item["status"], "reached", "{item:#}");
    }

    // 3. Flips: base_lang flips move to `not_generated` with `reason = "delegated-dependency"`
    // and are not executed; ext_lang's flip on `eval_ext_pos`/`eval_ext_nonpos` is distinguished!
    let flips = &doc["families"]["flips"];
    assert_eq!(flips["run"], true, "{flips:#}");
    let flip_items = flips["items"].as_array().unwrap();
    assert_eq!(flip_items.len(), 1, "{flip_items:#?}");
    assert_eq!(flip_items[0]["status"], "distinguished", "{flip_items:#?}");
    let not_generated = flips["not_generated"].as_array().unwrap();
    assert!(
        not_generated
            .iter()
            .any(|entry| entry["reason"] == "delegated-dependency"),
        "expected base_lang flips in not_generated: {not_generated:#?}"
    );
    assert_eq!(doc["summary"]["open"], 0, "{doc:#}");

    // 4. `summary.by_package` reports both packages accurately.
    assert_eq!(
        doc["summary"]["by_package"]["ext_lang"],
        json!({"obligations": 2, "covered": 2, "waived": 0, "open": 0, "delegated": 0})
    );
    assert_eq!(doc["summary"]["by_package"]["base_lang"]["obligations"], 0);
    assert!(
        doc["summary"]["by_package"]["base_lang"]["delegated"]
            .as_u64()
            .unwrap_or(0)
            >= 10
    );

    // 5. Cross-prompt 39 x 40: delegating `base_lang` MUST NOT hide `base_lang::BaseAssumed`
    // from `assumptions` or `[coverage.assumed_totals]` in `kink.lock`!
    let assumptions = &doc["assumptions"];
    assert_eq!(assumptions["counts"]["assumed_totals"], 1, "{assumptions:#}");
    assert_eq!(assumptions["assumed_totals"][0]["package"], "base_lang");
    assert_eq!(
        assumptions["assumed_totals"][0]["reason"],
        "base assumed totality"
    );

    let lock_path = workspace.directory.path().join("ext_lang/kink/kink.lock");
    let lock_text = fs::read_to_string(&lock_path).unwrap();
    assert!(
        lock_text.contains("delegate_packages = [\n  \"base_lang\",\n]\n"),
        "expected delegate_packages in [coverage.settings]:\n{lock_text}"
    );
    assert!(
        lock_text.contains("[coverage.assumed_totals]")
            && lock_text.contains("base assumed totality"),
        "expected delegated package's reachable assumed totality in kink.lock:\n{lock_text}"
    );

    // 6. Cross-prompt 39 x 41: `--output summary-json` omits covered & delegated items, collapses
    // `flips.not_generated` to `not_generated_counts`, filters `programs`, and preserves summary,
    // `by_package`, `assumptions`, and `lock`.
    let summary_out = workspace.run_krs(&[
        "kink",
        "coverage",
        "--package",
        "ext_lang",
        "--definition",
        "main",
        "--output",
        "summary-json",
    ]);
    assert!(
        summary_out.status.success(),
        "summary-json failed:\n{}",
        String::from_utf8_lossy(&summary_out.stderr)
    );
    let summary_doc: Value = serde_json::from_slice(&summary_out.stdout).unwrap();
    let mut expected_summary = doc["summary"].clone();
    expected_summary["computed"] = json!(0);
    assert_eq!(summary_doc["summary"], expected_summary);
    assert_eq!(summary_doc["assumptions"], doc["assumptions"]);
    assert!(
        summary_doc["families"]["rules"]["items"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert!(
        summary_doc["families"]["rules"]["omitted_items"]
            .as_u64()
            .unwrap()
            >= 12
    );
    assert!(
        summary_doc["families"]["syntax"]["items"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert_eq!(summary_doc["families"]["syntax"]["omitted_items"], 2);
    assert!(
        summary_doc["families"]["flips"]["items"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert_eq!(summary_doc["families"]["flips"]["omitted_items"], 1);
    assert!(summary_doc["families"]["flips"].get("not_generated").is_none());
    assert!(
        summary_doc["families"]["flips"]["not_generated_counts"]["delegated-dependency"]
            .as_u64()
            .unwrap_or(0)
            >= 1
    );
    assert!(summary_doc["programs"].as_array().unwrap().is_empty());
    assert_eq!(
        summary_doc["programs_summary"],
        json!({"total": 3, "comparable": 3, "omitted": 3})
    );

    // 7. Fail-closed validation: root package, unknown package, and duplicates are all refused.
    for (bad_cfg, expected_substr) in [
        (
            "[coverage]\ndelegate_packages = [\"ext_lang\"]\n",
            "root package",
        ),
        (
            "[coverage]\ndelegate_packages = [\"unknown_dep\"]\n",
            "unknown dependency package",
        ),
        (
            "[coverage]\ndelegate_packages = [\"base_lang\", \"base_lang\"]\n",
            "twice",
        ),
    ] {
        workspace.write("ext_lang/kink/FLOW.toml", &flow_toml(bad_cfg));
        let rejected = workspace.run_krs(&[
            "kink",
            "coverage",
            "--package",
            "ext_lang",
            "--definition",
            "main",
            "--tier",
            "1",
        ]);
        assert!(
            !rejected.status.success(),
            "expected refusal for {bad_cfg}, got stdout:\n{}",
            String::from_utf8_lossy(&rejected.stdout)
        );
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&rejected.stdout),
            String::from_utf8_lossy(&rejected.stderr)
        );
        assert!(
            combined.contains(expected_substr),
            "expected `{expected_substr}` in refusal for {bad_cfg}, got:\n{combined}"
        );
    }
}
