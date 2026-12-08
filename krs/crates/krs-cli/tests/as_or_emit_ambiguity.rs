//! Regression tests for unambiguous `.k` emission of `#as` aliases and `#Or` alternatives
//! whose inner patterns are open on the side facing `#as` / `#Or` (such as list concatenation
//! `xs @ [_, ..]`, map/set patterns, and infix constructors), verified end-to-end through
//! `krs run`, `krs kink emit`, and `krs kink compare`.

#![cfg(feature = "kink")]

use std::fs;
use std::path::Path;
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};

const APP: &str = r#"use k::KResult;
use k::Term;
use k::builtin::{Int, KSequence, List, Map, Set};

k::sorts! {
    Prog: k::KItem;
    Expr: KResult;
}

#[k::constructors(sort = Expr, result = KResult)]
#[k::precedence((Lit) > left (Add))]
pub enum ExprSyntax {
    #[k::syntax("lit ( {n} )")]
    Lit { n: Int },
    #[k::syntax("{lhs} + {rhs}")]
    Add { lhs: Expr, rhs: Expr },
}

#[k::constructors(sort = Prog, result = KResult)]
pub enum ProgSyntax {
    #[k::syntax("list3 ( {a} , {b} , {c} )")]
    List3 { a: Int, b: Int, c: Int },
    #[k::syntax("list0")]
    List0(),
    #[k::syntax("expr ( {e} )")]
    CheckExpr { e: Expr },
    #[k::syntax("map ( {v} )")]
    CheckMap { v: Int },
    #[k::syntax("set ( {v} )")]
    CheckSet { v: Int },
    #[k::syntax("done")]
    Done(),
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
    #[k::cell(name = "env")]
    pub env: Map,
    #[k::cell(name = "out")]
    pub out: Int,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] program: Prog) -> Self {
        Self {
            k: k::k![program],
            env: k::builtin::map::update(
                k::builtin::map::update(k::builtin::map::empty(), 0, 7),
                1,
                99,
            ),
            out: 0,
        }
    }
}

#[k::function(total, internal)]
pub fn HandleList(xs: Term<List>) -> Term<Int> {
    k::builtin::list::size(xs)
}

#[k::function(total, internal)]
pub fn CheckList(xs: Term<List>) -> Term<Int>;

k::equations! {
    for CheckList;
    nonempty: (xs @ [_, ..]) => HandleList(xs);
    empty: ([]) => 0;
}

#[k::function(total, internal)]
pub fn OrList(xs: Term<List>) -> Term<Int>;

k::equations! {
    for OrList;
    one_or_two: ([1, ..] | [2, ..]) => 1;
    #[k::equation(owise)]
    or_other: (_) => 0;
}

#[k::function(total, internal)]
pub fn CheckSetAlias(s: Term<Set>) -> Term<Int>;

k::equations! {
    for CheckSetAlias;
    has_one: (s @ k::builtin::set::concat(k::builtin::set::item(1), _)) => k::builtin::set::size(s);
    #[k::equation(owise)]
    set_other: (_) => 0;
}

#[k::function(total, internal)]
pub fn EchoExpr(e: Term<Expr>) -> Term<Int> {
    match e {
        ExprSyntax::Add {
            lhs: ExprSyntax::Lit { n: a },
            rhs: ExprSyntax::Lit { n: b },
        } => a + b,
        _ => 0,
    }
}

#[k::function(total, internal)]
pub fn CheckExprAlias(e: Term<Expr>) -> Term<Int>;

k::equations! {
    for CheckExprAlias;
    use ExprSyntax::*;
    added: (e @ Add { lhs: _, rhs: _ }) => EchoExpr(e);
    #[k::equation(owise)]
    expr_other: (_) => 0;
}

k::rules! {
    for Machine;
    use ProgSyntax::*;

    run_list3: { k: [List3 { a, b, c }, ..], out: _ } => {
        k: [Done(), ..],
        out: CheckList([a, b, c]) * 10 + OrList([a, b, c]),
    };

    run_list0: { k: [List0(), ..], out: _ } => {
        k: [Done(), ..],
        out: CheckList([]),
    };

    run_expr: { k: [CheckExpr { e }, ..], out: _ } => {
        k: [Done(), ..],
        out: CheckExprAlias(e),
    };

    run_map: { k: [CheckMap { v: _ }, ..], env: m @ { 0 -> _, .. }, out: _ } => {
        k: [Done(), ..],
        out: k::builtin::map::size(m),
    };

    run_set: { k: [CheckSet { v }, ..], out: _ } => {
        k: [Done(), ..],
        out: CheckSetAlias(k::builtin::set::concat(k::builtin::set::item(1), k::builtin::set::item(v))),
    };
}
"#;

fn write_fixture() -> (TempDir, std::path::PathBuf) {
    let dir = temp_dir();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("kink/cases")).unwrap();
    let krs_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("krs");
    fs::write(
        root.join("Cargo.toml"),
        format!(
            r#"[package]
name = "as_or_app"
version = "0.1.0"
edition = "2024"

[dependencies]
k = {{ package = "krs", path = "{}" }}

[package.metadata.krs]
k-namespace = "ORG-KRS-AS-OR-TEST"

[package.metadata.krs.definitions.app]
"#,
            krs_root.display()
        ),
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), APP).unwrap();

    fs::write(
        root.join("kink/cases/list3.toml"),
        r#"[inputs]
PGM = { List3 = { a = 1, b = 2, c = 3 } }
"#,
    )
    .unwrap();
    fs::write(
        root.join("kink/cases/expr.toml"),
        r#"[inputs]
PGM = { CheckExpr = { e = { Add = { lhs = { Lit = { n = 4 } }, rhs = { Lit = { n = 5 } } } } } }
"#,
    )
    .unwrap();
    fs::write(
        root.join("kink/cases/map.toml"),
        r#"[inputs]
PGM = { CheckMap = { v = 7 } }
"#,
    )
    .unwrap();
    fs::write(
        root.join("kink/cases/set.toml"),
        r#"[inputs]
PGM = { CheckSet = { v = 2 } }
"#,
    )
    .unwrap();

    // External oracle answering the exact expected `out` cell for each case (matching `krs run`).
    let oracle = root.join("oracle.sh");
    fs::write(
        &oracle,
        r#"#!/usr/bin/env bash
set -euo pipefail
req=$(cat)
case "$req" in
  *"List3"*) out=31 ;;
  *"CheckExpr"*) out=9 ;;
  *"CheckMap"*) out=2 ;;
  *"CheckSet"*) out=2 ;;
  *) echo "unexpected input: $req" >&2; exit 1 ;;
esac
printf '{"end":"final","cells":{"out":%s},"readings":[]}\n' "$out"
"#,
    )
    .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&oracle, fs::Permissions::from_mode(0o755)).unwrap();
    }

    fs::create_dir_all(root.join("kink")).unwrap();
    fs::write(
        root.join("kink/FLOW.toml"),
        format!(
            r#"[spec]
krs = {{ package = "as_or_app", definition = "app" }}

[budget]
time_ms = 600000

[[program]]
cases = "cases/list3.toml"

[[program]]
cases = "cases/expr.toml"

[[program]]
cases = "cases/map.toml"

[[program]]
cases = "cases/set.toml"

[[projection]]
name = "out"
compare = ["out"]

[[implementation]]
name = "ref"
command = ["{}"]
given = "inputs"
omits = ["k", "env"]
views = [{{ projection = "out", required = true }}]
"#,
            oracle.display()
        ),
    )
    .unwrap();

    let manifest = root.join("Cargo.toml");
    (dir, manifest)
}

fn run_krs(target: &SharedFixtureTarget, manifest: &Path, subcommand: &[&str], args: &[&str]) -> Output {
    let mut command = krs_command(env!("CARGO_BIN_EXE_krs"));
    fixture_build_env(&mut command, target.path());
    command
        .args(subcommand)
        .arg("--manifest-path")
        .arg(manifest)
        .args(["--package", "as_or_app", "--definition", "app"])
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn list_map_set_infix_as_and_or_emit_unambiguous_k_and_kink_compare_matches_krs_run() {
    let target = shared_fixture_target();
    let (dir, manifest) = write_fixture();
    let root = dir.path();

    // 1. `krs kink emit` writes `kink/definition.k` with unambiguous parentheses around open
    // patterns under `#as` and open alternatives under `#Or`.
    let kink_dir = root.join("kink");
    let kink_emit = run_krs(
        &target,
        &manifest,
        &["kink", "emit"],
        &["--corpus", kink_dir.to_str().unwrap()],
    );
    assert!(
        kink_emit.status.success(),
        "krs kink emit failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&kink_emit.stdout),
        String::from_utf8_lossy(&kink_emit.stderr),
    );
    let k_source = fs::read_to_string(kink_dir.join("definition.k")).unwrap();
    assert!(
        k_source.contains("( ( ListItem(_:KItem) _:List ) #as Xs:List )"),
        "expected parenthesized list-concat #as in emitted K:\n{k_source}"
    );
    assert!(
        k_source.contains("( ( 0 |-> _:KItem _:Map ) #as M:Map )"),
        "expected parenthesized map-concat #as in emitted K:\n{k_source}"
    );
    assert!(
        k_source.contains("( ( SetItem(1) _:Set ) #as S:Set )"),
        "expected parenthesized set-concat #as in emitted K:\n{k_source}"
    );
    assert!(
        k_source.contains("( ( _:Expr + _:Expr ) #as E:Expr )"),
        "expected parenthesized infix-constructor #as in emitted K:\n{k_source}"
    );
    assert!(
        k_source.contains("( ( ListItem(1) _:List ) #Or ( ListItem(2) _:List ) )"),
        "expected parenthesized list-concat #Or in emitted K:\n{k_source}"
    );

    // 2. `krs run --case` produces the exact expected end for multi-element list3.
    let run_out = run_krs(
        &target,
        &manifest,
        &["run"],
        &[
            "--case",
            root.join("kink/cases/list3.toml").to_str().unwrap(),
            "--output",
            "end",
        ],
    );
    assert!(
        run_out.status.success(),
        "krs run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr),
    );
    let run_end = String::from_utf8_lossy(&run_out.stdout);
    assert!(run_end.contains("\"out\":31"), "unexpected end:\n{run_end}");

    // 3. `krs kink compare` parses the emitted K unambiguously and agrees with the oracle
    // (which encodes the exact `krs run` answers for list3, expr, map, and set).
    let kink_compare = run_krs(
        &target,
        &manifest,
        &["kink", "compare"],
        &["--corpus", kink_dir.to_str().unwrap()],
    );
    assert!(
        kink_compare.status.success(),
        "krs kink compare failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&kink_compare.stdout),
        String::from_utf8_lossy(&kink_compare.stderr),
    );
}
