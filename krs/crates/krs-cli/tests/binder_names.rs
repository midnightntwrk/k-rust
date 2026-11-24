//! A binder spelled as a name the definition declares is refused
//! (`krs::analysis::binder-spells-declaration`): in a pattern a bare name binds a variable that
//! matches every term, so `Skip` beside the constructor `Skip()`, a sort's name, or a constant's
//! name read as that item states a sentence that applies to every term there. Every module's
//! declarations count, imported or not. Declaring the binder's sort states a variable, and is
//! accepted.

use std::fs;
use std::path::{Path, PathBuf};

use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};

const PREAMBLE: &str = r#"
use k::builtin::{Bool, KSequence};
use k::{KItem, KResult, Term};

k::sorts! {
    Stmt;
    impl KItem for Name;
}

#[k::token(regex = r"[A-Za-z][A-Za-z0-9]*")]
pub struct Name(pub String);

#[k::constructors(sort = Stmt, result = KResult)]
#[k::precedence((Skip, Seq))]
pub enum StmtSyntax {
    #[k::syntax("skip")]
    Skip(),
    #[k::syntax("seq {first} {second}")]
    Seq { first: Stmt, second: Stmt },
}

pub mod names {
    use super::Name;

    /// A constant spelled as a sort name would be (`SortBool`), declared in another module.
    #[k::constant]
    #[allow(non_upper_case_globals)]
    pub const SortBool: Name = k::lexeme!(Name, "SortBool");
}

#[k::function(total, sort = Bool)]
struct Probe {
    n: Term<Name>,
}

#[k::function(total, sort = Bool)]
struct FirstIs {
    s: Term<Stmt>,
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Stmt) -> Self {
        Self { k: k::k![pgm] }
    }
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
            "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"ORG-KRS-BINDER-NAMES\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
            krs_path(),
        ),
    )
    .unwrap();
    directory.join("Cargo.toml")
}

/// Runs `krs check` on the package's `main` definition.
fn check(target: &Path, manifest: &Path) -> (bool, String) {
    let package = manifest
        .parent()
        .and_then(Path::file_name)
        .and_then(|name| name.to_str())
        .unwrap();
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    let output = process
        .args(["check", "--manifest-path"])
        .arg(manifest)
        .args(["--package", package, "--definition", "main"])
        .env("NO_COLOR", "1")
        .env("KRS_STAGE_CACHE_DIR", target.join("stages"))
        .output()
        .unwrap();
    (
        output.status.success(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// The first error's headline and the source text its caret marks.
fn first_error(stderr: &str) -> Option<(String, String)> {
    let lines = stderr.lines().collect::<Vec<_>>();
    let index = lines.iter().position(|line| line.starts_with("error["))?;
    // `--> path`, ` |`, `N | source`, ` |   ^^^`.
    let marked = lines
        .get(index + 3)
        .zip(lines.get(index + 4))
        .and_then(|(source, carets)| {
            let source = source.split_once(" | ")?.1;
            let carets = carets.split_once(" | ")?.1;
            let start = carets.find('^')?;
            let width = carets[start..].chars().take_while(|c| *c == '^').count();
            source.get(start..start + width).map(str::to_owned)
        })
        .unwrap_or_default();
    Some((lines[index].to_owned(), marked))
}

fn refusal(binder: &str, rule: &str, declared: &str, others: &str) -> String {
    format!(
        "error[krs::analysis::binder-spells-declaration]: `{binder}` in `{rule}` is spelled as {declared}, but a bare name in a pattern binds unless it is spelled as a constant, so here it is a variable that matches every term where it stands: to match that item, write it as a term (`{binder}()` for a constructor with no fields, or a path to it); to bind a variable, rename the binder, or declare its sort (`{binder}: Term<S>` as a rule fn's parameter, `where {binder}: S` in a readable rule){others}"
    )
}

/// A nested unit constructor's name, a sort's name and a constant's name declared in another
/// module, each written bare where a pattern binds, are refused at the binder; the first refusal
/// names the definition's other such binders.
#[test]
fn a_binder_spelled_as_a_declared_name_is_refused() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let constructor = "the constructor or function `Skip` of `{package}`";
    let cases = [
        (
            "nested-unit-constructor",
            "#[k::equation]\nfn first_skip(k::term![FirstIs(StmtSyntax::Seq { first: Skip, .. })]: Term<Bool>) -> Term<Bool> {\n    true\n}\n",
            refusal("Skip", "first_skip", constructor, ""),
            "Skip",
        ),
        (
            "sort-name",
            "#[k::equation]\nfn any_name(k::term![Probe(Stmt)]: Term<Bool>) -> Term<Bool> {\n    true\n}\n",
            refusal("Stmt", "any_name", "the sort `Stmt` of `{package}`", ""),
            "Stmt",
        ),
        (
            "constant-elsewhere",
            "#[k::equation]\n#[allow(non_snake_case)]\nfn sort_bool(k::term![Probe(SortBool)]: Term<Bool>) -> Term<Bool> {\n    true\n}\n",
            refusal(
                "SortBool",
                "sort_bool",
                "the constant `names::SortBool` of `{package}`",
                "",
            ),
            "SortBool",
        ),
        (
            "readable-rule",
            "k::rules! {\n    for Machine;\n\n    drop: { k: [StmtSyntax::Seq { first: Skip, second: s }, ..] } => { k: [s, ..] };\n}\n",
            refusal("Skip", "drop", constructor, ""),
            "Skip",
        ),
        (
            "several",
            "#[k::equation]\nfn any_name(k::term![Probe(Stmt)]: Term<Bool>) -> Term<Bool> {\n    true\n}\n#[k::equation]\n#[allow(non_snake_case)]\nfn sort_bool(k::term![Probe(SortBool)]: Term<Bool>) -> Term<Bool> {\n    true\n}\n",
            refusal(
                "Stmt",
                "any_name",
                "the sort `Stmt` of `{package}`",
                "; the definition's other binders spelled as declared names: `SortBool` in `sort_bool`",
            ),
            "Stmt",
        ),
    ];
    for (name, body, headline, marked) in cases {
        let manifest = package(temporary.path(), name, body);
        let (success, stderr) = check(target.path(), &manifest);
        assert!(!success, "{name}: krs check unexpectedly passed:\n{stderr}");
        assert_eq!(
            first_error(&stderr),
            Some((headline.replace("{package}", name), marked.to_owned())),
            "{name}:\n{stderr}"
        );
    }
}

/// A binder whose sort the sentence declares is a variable by the author's statement: a rule fn's
/// typed parameter and a readable rule's `where` are accepted.
#[test]
fn a_binder_whose_sort_is_declared_states_a_variable() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    for (name, body) in [
        (
            "typed-parameter",
            "#[k::equation]\n#[allow(non_snake_case)]\nfn first_any(Skip: Term<Stmt>, k::term![FirstIs(StmtSyntax::Seq { first: Skip, .. })]: Term<Bool>) -> Term<Bool> {\n    true\n}\n",
        ),
        (
            "readable-where",
            "k::rules! {\n    for Machine;\n\n    drop: { k: [StmtSyntax::Seq { first: Skip, second: s }, ..] } => { k: [s, ..] } where Skip: Stmt;\n}\n",
        ),
    ] {
        let manifest = package(temporary.path(), name, body);
        let (success, stderr) = check(target.path(), &manifest);
        assert!(
            !stderr.contains("binder-spells-declaration"),
            "{name}:\n{stderr}"
        );
        assert!(success, "{name}:\n{stderr}");
    }
}
