//! The two leaves of K's rule text with no sort of their own, `_` and `#token("v","S")`, are
//! emitted with the sort the IR gives them, `_:S` and `#token("v","S")::S`, so the K text parses
//! to the one term KRS means wherever they stand. The witness is a grammar whose productions
//! differ only in one field's sort: `Item ::= KwLeft Int | KwRight Int` (a keyword token),
//! `Item ::= Left ";" Int | Right ";" Int` (an operand), and `Doc ::= Attrs Mods` beside the cons
//! `Mods ::= Mod Mods`, whose juxtaposition K also reads as `Bag` and `Map` concatenation. A bare
//! `_` or `#token` there has a reading under each production; with its sort, one. The readable
//! rules and their `cells!` twins emit the same text, and the program runs to the same answers.

use std::fs;
use std::path::{Path, PathBuf};

use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};

const GRAMMAR: &str = r#"
use k::builtin::{Int, KSequence};
use k::KResult;

k::sorts! {
    Item;
    Left;
    Right;
    Attrs;
    Mod;
    Doc: Item;
    Answer: KResult;
}

#[k::token(regex = r"lk", prec = 1)]
pub struct KwLeft(pub String);

#[k::token(regex = r"rk", prec = 1)]
pub struct KwRight(pub String);

#[k::constructors(sort = Left, result = KResult)]
pub enum Lt {
    #[k::syntax("l")]
    L(),
}

#[k::constructors(sort = Right, result = KResult)]
pub enum Rt {
    #[k::syntax("r")]
    R(),
}

#[k::constructors(sort = Attrs, result = KResult)]
pub enum At {
    #[k::syntax("[ ]")]
    NoAttrs(),
}

#[k::constructors(sort = Mod, result = KResult)]
pub enum Md {
    #[k::syntax("m")]
    M(),
}

#[k::syntax_list(separator = "", non_empty)]
pub enum Mods {
    Cons { head: Mod, tail: Mods },
    Nil(),
}

#[k::constructor(sort = Doc, syntax = "{attrs} {mods}")]
pub struct DocOf {
    pub attrs: k::Term<dyn AttrsSort>,
    pub mods: k::Term<Mods>,
}

#[k::constructors(sort = Item, result = KResult)]
#[rustfmt::skip]
pub enum It {
    #[k::syntax("{kw} {n}")] KeyLeft { kw: KwLeft, n: Int },
    #[k::syntax("{kw} {n}")] KeyRight { kw: KwRight, n: Int },
    #[k::syntax("{a} ; {n}")] WithLeft { a: Left, n: Int },
    #[k::syntax("{b} ; {n}")] WithRight { b: Right, n: Int },
}

#[k::constructors(sort = Answer, result = KResult)]
pub enum An {
    #[k::syntax("got {value}")]
    Got { value: Int },
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Item) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;

const READABLE: &str = r#"
k::rules! {
    for Machine;
    use It::*;
    use An::*;

    key_left: { k: [KeyLeft(k::lexeme!(KwLeft, "lk"), n), ..] } => { k: [Got(n + 100), ..] };
    key_right: { k: [KeyRight(k::lexeme!(KwRight, "rk"), n), ..] } => { k: [Got(n + 200), ..] };
    with_left: { k: [WithLeft(_, n), ..] } => { k: [Got(n + 300), ..] };
    with_right: { k: [WithRight(_, n), ..] } => { k: [Got(n + 400), ..] };
    doc: { k: [DocOf { attrs: _, mods: _ }, ..] } => { k: [Got(500), ..] };
}
"#;

const CELLS: &str = r#"
#[k::rule(label = "key-left")]
pub fn key_left(
    n: k::Term<Int>,
    k::cells! {
        k: k::configuration::KCell(crate::It::KeyLeft(k::lexeme!(crate::KwLeft, "lk"), n), ..),
    }: crate::Machine,
) -> crate::Machine {
    k::cells! { k: k::configuration::KCell(crate::An::Got(n + 100), ..) }
}

#[k::rule(label = "key-right")]
pub fn key_right(
    n: k::Term<Int>,
    k::cells! {
        k: k::configuration::KCell(crate::It::KeyRight(k::lexeme!(crate::KwRight, "rk"), n), ..),
    }: crate::Machine,
) -> crate::Machine {
    k::cells! { k: k::configuration::KCell(crate::An::Got(n + 200), ..) }
}

#[k::rule(label = "with-left")]
pub fn with_left(
    n: k::Term<Int>,
    k::cells! { k: k::configuration::KCell(crate::It::WithLeft(_, n), ..) }: crate::Machine,
) -> crate::Machine {
    k::cells! { k: k::configuration::KCell(crate::An::Got(n + 300), ..) }
}

#[k::rule(label = "with-right")]
pub fn with_right(
    n: k::Term<Int>,
    k::cells! { k: k::configuration::KCell(crate::It::WithRight(_, n), ..) }: crate::Machine,
) -> crate::Machine {
    k::cells! { k: k::configuration::KCell(crate::An::Got(n + 400), ..) }
}

#[k::rule(label = "doc")]
pub fn doc(
    k::cells! {
        k: k::configuration::KCell(crate::DocOf { attrs: _, mods: _ }, ..),
    }: crate::Machine,
) -> crate::Machine {
    k::cells! { k: k::configuration::KCell(crate::An::Got(500), ..) }
}
"#;

const PACKAGE: &str = "sorted-leaves";

fn krs_path() -> String {
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    serde_json::to_string(krs.to_str().unwrap()).unwrap()
}

fn package(root: &Path, directory: &str, rules: &str) -> PathBuf {
    let directory = root.join(directory);
    fs::create_dir_all(directory.join("src")).unwrap();
    fs::write(directory.join("src/lib.rs"), format!("{GRAMMAR}{rules}")).unwrap();
    fs::write(
        directory.join("Cargo.toml"),
        format!(
            "[package]\nname = \"{PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"ORG-KRS-SORTED-LEAVES\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
            krs_path(),
        ),
    )
    .unwrap();
    directory.join("Cargo.toml")
}

fn krs(target: &Path, manifest: &Path, command: &str, extra: &[&str]) -> (bool, String, String) {
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    let output = process
        .args([command, "--manifest-path"])
        .arg(manifest)
        .args(["--package", PACKAGE, "--definition", "main"])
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

/// Each rule's label and body (the line after `rule [label]:`) in the emitted `definition.k`.
fn rules(target: &Path, manifest: &Path) -> Vec<(String, String)> {
    let output = manifest.with_file_name("emitted");
    let (success, _, stderr) = krs(
        target,
        manifest,
        "emit-k",
        &["--output", output.to_str().unwrap()],
    );
    assert!(success, "{stderr}");
    let k = fs::read_to_string(output.join("definition.k")).unwrap();
    let lines = k.lines().map(str::trim).collect::<Vec<_>>();
    let mut rules = lines
        .windows(2)
        .filter_map(|pair| {
            let label = pair[0].strip_prefix("rule [")?.strip_suffix("]:")?;
            Some((label.to_owned(), pair[1].to_owned()))
        })
        .collect::<Vec<_>>();
    rules.sort();
    rules
}

/// The `k` cell after `krs run` of `program`.
fn run(target: &Path, manifest: &Path, program: &str) -> String {
    let file = manifest.with_file_name("program.txt");
    fs::write(&file, program).unwrap();
    let (success, stdout, stderr) = krs(target, manifest, "run", &[file.to_str().unwrap()]);
    let state = stdout
        .lines()
        .map(str::trim)
        .skip_while(|line| *line != "<k>")
        .skip(1)
        .take_while(|line| *line != "</k>")
        .collect::<Vec<_>>()
        .join(" ");
    assert!(
        !state.is_empty(),
        "`krs run {program}` ({success}):\n{stdout}\n{stderr}"
    );
    format!("{program} => {state}")
}

#[test]
fn wildcards_and_tokens_state_their_sort_where_fields_differ_only_in_sort() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let readable = package(temporary.path(), "readable", READABLE);
    let cells = package(temporary.path(), "cells", CELLS);
    let emitted = rules(target.path(), &readable);
    expect_test::expect![[r#"
        doc: <k> _:Attrs _:Mods => got 500 ... </k>
        key-left: <k> #token("lk","KwLeft")::KwLeft N:Int => got N:Int +Int 100 ... </k>
        key-right: <k> #token("rk","KwRight")::KwRight N:Int => got N:Int +Int 200 ... </k>
        with-left: <k> _:Left ; N:Int => got N:Int +Int 300 ... </k>
        with-right: <k> _:Right ; N:Int => got N:Int +Int 400 ... </k>"#]]
    .assert_eq(
        &emitted
            .iter()
            .map(|(label, body)| format!("{label}: {body}"))
            .collect::<Vec<_>>()
            .join("\n"),
    );
    assert_eq!(rules(target.path(), &cells), emitted);
    expect_test::expect![[r"
        lk 5 => got 105 ~> .K
        rk 5 => got 205 ~> .K
        l ; 5 => got 305 ~> .K
        r ; 5 => got 405 ~> .K
        [ ] m m => got 500 ~> .K"]]
    .assert_eq(
        &["lk 5", "rk 5", "l ; 5", "r ; 5", "[ ] m m"]
            .map(|program| run(target.path(), &readable, program))
            .join("\n"),
    );
}
