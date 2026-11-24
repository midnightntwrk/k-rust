//! The sort of a rule fn's rewrite, when its subject's sort and its result's differ.
//!
//! A transition replaces the computation's first item, which its subject matches, by its result:
//! every item is a `KItem`, so the step is meaningful whatever the two sorts are, and it is stated
//! at the least sort both sides are below (`KItem` where they have several least ones). An
//! equation, a simplification, an alias or desugar clause and an `anywhere` rule replace a term in
//! place, so a result below the subject's sort is stated at the subject's sort, and a result of a
//! sort not below it is refused with the kind's own reason. None of these is an internal error.

use std::fs;
use std::path::{Path, PathBuf};

use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};

const PREAMBLE: &str = r#"
use k::builtin::{Int, KSequence};
use k::{KResult, Term};

k::sorts! {
    Exp;
    impl Exp for Int;
    Small: Exp;
    Outcome: KResult;
    Left;
    Right;
    Ay: Exp + Left + Right;
    Bee: Left + Right + KResult;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum ExpSyntax {
    #[k::syntax("go {n}")]
    Go { n: Int },
    #[k::syntax("back {n}")]
    Back { n: Int },
    #[k::syntax("wrap {n}")]
    Wrap { n: Int },
    #[k::syntax("al {n}")]
    #[k::alias]
    Al { n: Int },
    #[k::syntax("ds {n}")]
    #[k::desugar]
    Ds { n: Int },
}

#[k::constructors(sort = Small, result = KResult)]
pub enum SmallSyntax {
    #[k::syntax("tiny {n}")]
    Tiny { n: Int },
}

#[k::constructors(sort = Outcome, result = KResult)]
pub enum OutcomeSyntax {
    #[k::syntax("done {n}")]
    Done { n: Int },
}

#[k::constructors(sort = Ay, result = KResult)]
pub enum AySyntax {
    #[k::syntax("ay {n}")]
    MkAy { n: Int },
}

#[k::constructors(sort = Bee, result = KResult)]
pub enum BeeSyntax {
    #[k::syntax("bee {n}")]
    MkBee { n: Int },
}

#[k::function(total, sort = Exp)]
struct Pick {
    n: Term<Int>,
}

#[k::alias]
fn al(k::term![ExpSyntax::Al { n }]: Term<Exp>) -> Term<Small> {
    SmallSyntax::Tiny { n }
}

#[k::desugar]
fn ds(k::term![ExpSyntax::Ds { n }]: Term<Exp>) -> Term<Small> {
    SmallSyntax::Tiny { n }
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Exp) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;

/// Every sentence whose result's sort differs from its subject's and that has a meaning.
const ACCEPTED: &str = r#"
/// The KKKRS spike's shape: a subject of one sort, a result of an unrelated `KResult` sort.
#[k::rule(label = "finish")]
fn finish(k::term![ExpSyntax::Go { n }]: Term<Exp>) -> Term<dyn OutcomeSort> {
    OutcomeSyntax::Done { n }
}

/// A result below the subject's sort.
#[k::rule(label = "lower")]
fn lower(k::term![ExpSyntax::Back { n }]: Term<Exp>) -> Term<Int> {
    n
}

/// A result above the subject's sort, as before.
#[k::rule(label = "raise")]
fn raise(k::term![SmallSyntax::Tiny { n }]: Term<Small>) -> Term<Exp> {
    ExpSyntax::Go { n }
}

/// `Ay` and `Bee` are both below `Left` and `Right`, neither of which is below the other.
#[k::rule(label = "cross")]
fn cross(k::term![AySyntax::MkAy { n }]: Term<Ay>) -> Term<Bee> {
    BeeSyntax::MkBee { n }
}

#[k::rule(anywhere, label = "unwrap")]
fn unwrap(k::term![ExpSyntax::Wrap { n }]: Term<Exp>) -> Term<Int> {
    n
}

#[k::equation]
fn pick(k::term![Pick(n)]: Term<Exp>) -> Term<Int> {
    n
}

#[k::simplification]
fn pick_again(k::term![Pick(n)]: Term<Exp>) -> Term<Int> {
    n
}
"#;

fn krs_path() -> String {
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    serde_json::to_string(krs.to_str().unwrap()).unwrap()
}

/// Writes a one-package workspace whose library is the preamble and `body`.
fn package(root: &Path, name: &str, body: &str) -> PathBuf {
    let directory = root.join(name);
    fs::create_dir_all(directory.join("src")).unwrap();
    fs::write(directory.join("src/lib.rs"), format!("{PREAMBLE}{body}")).unwrap();
    fs::write(
        directory.join("Cargo.toml"),
        format!(
            "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"ORG-KRS-REWRITE-SORTS\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
            krs_path(),
        ),
    )
    .unwrap();
    directory.join("Cargo.toml")
}

/// Runs `krs <command>` on the package's `main` definition.
fn krs(target: &Path, manifest: &Path, command: &str, extra: &[&str]) -> (bool, String, String) {
    let package = manifest
        .parent()
        .and_then(Path::file_name)
        .and_then(|name| name.to_str())
        .unwrap();
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    let output = process
        .args([command, "--manifest-path"])
        .arg(manifest)
        .args(["--package", package, "--definition", "main"])
        .args(extra)
        .env("NO_COLOR", "1")
        .env("KRS_STAGE_CACHE_DIR", target.join("stages"))
        .output()
        .unwrap();
    (
        output.status.success(),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// `krs check` accepts every such sentence on every route, and each transition replaces the
/// computation's first item by its result.
#[test]
fn a_rule_whose_result_sort_differs_from_its_subjects_is_stated_where_both_sides_stand() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = package(temporary.path(), "rewrite-sorts", ACCEPTED);
    let (success, _, stderr) = krs(target.path(), &manifest, "check", &[]);
    assert!(success, "{stderr}");
    for (program, end) in [
        ("go 3", "<k> done 3 ~> .K </k>"),
        ("back 3", "<k> 3 ~> .K </k>"),
        ("tiny 3", "<k> done 3 ~> .K </k>"),
        ("ay 4", "<k> bee 4 ~> .K </k>"),
        ("wrap 5", "<k> 5 ~> .K </k>"),
    ] {
        let file = manifest.with_file_name("program.txt");
        fs::write(&file, program).unwrap();
        let (_, stdout, stderr) = krs(target.path(), &manifest, "run", &[file.to_str().unwrap()]);
        let flat = stdout.split_whitespace().collect::<Vec<_>>().join(" ");
        assert_eq!(flat, end, "{program}:\n{stderr}");
    }
}

/// An `anywhere` rule replaces its subject where it stands, so a result whose sort is not below
/// the subject's is refused, naming the rule and both sorts.
#[test]
fn an_anywhere_rule_whose_result_is_not_below_its_subject_is_refused() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let refusal = |result: &str, subject: &str| {
        format!(
            "error[krs::analysis::invalid-term]: invalid descriptor term for ORG-KRS-REWRITE-SORTS::r (rule): the result of anywhere rule `r` has sort `{result}`, which is not below `{subject}`, the sort of its subject: an `anywhere` rule replaces the term its subject matches where that term stands, inside any other term, and where it stands as a field of sort `{subject}` a term of sort `{result}` is no term; write a result of sort `{subject}`, or of a sort below it, or drop `anywhere` for a step that replaces the computation's first item"
        )
    };
    for (name, body, expected) in [
        (
            "anywhere-unrelated",
            "#[k::rule(anywhere, label = \"r\")]\nfn r(k::term![ExpSyntax::Go { n }]: Term<Exp>) -> Term<dyn OutcomeSort> {\n    OutcomeSyntax::Done { n }\n}\n",
            refusal("Outcome", "Exp"),
        ),
        (
            "anywhere-above",
            "#[k::rule(anywhere, label = \"r\")]\nfn r(k::term![SmallSyntax::Tiny { n }]: Term<Small>) -> Term<Exp> {\n    ExpSyntax::Go { n }\n}\n",
            refusal("Exp", "Small"),
        ),
    ] {
        let manifest = package(temporary.path(), name, body);
        let (success, _, stderr) = krs(target.path(), &manifest, "check", &[]);
        assert!(!success, "{name}: krs check unexpectedly passed:\n{stderr}");
        assert_eq!(
            stderr.lines().find(|line| line.starts_with("error[")),
            Some(expected.as_str()),
            "{name}:\n{stderr}"
        );
    }
}
