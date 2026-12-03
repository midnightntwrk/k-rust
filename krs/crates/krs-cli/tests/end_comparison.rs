//! `krs-exec` ends and their comparison on an authored definition: a run's and a search's ends
//! read by Rust field path (stopped, undefined and depth-bound ends included), end documents
//! written and read back, the compared cells (unobservable ones left out, narrowing), the first
//! difference's path and values (a value with no document shown as K text, a constructor's field
//! named with its constructor, a `Map` collection's instances paired by key), the rules for sets
//! of ends, and what is no end: an inconclusive run and a constrained state.
//!
//! The fixture (`fixtures/ends`) copies every configuration variable into its own cell, so a run
//! of depth 0 ends with the values it was given; `toss` steps to `done(0)` or `done(1)`, and
//! `finish(v)` to `done(v)` by the rule `finish`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

use k_rust::kore::ast::{KoreString, Pattern, Sort, Symbol, Variable, VariableKind};
use krs_exec::{
    Compared, Comparison, CompiledStage, ConfigInputs, ConfigValue, DIFFERENCE_FORMAT,
    DifferenceAt, End, EndCells, EndClass, EndError, Ends, Halt, NoFiles, RunOptions, SearchMode,
    SearchOptions, SearchReport, Semantics, Side, Solution, StopRules, Value,
};
use krs_ir::measure::Timings;
use krs_ir_levels::DefinitionIr;
use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};
use serde_json::{Value as Json, json};

const FIXTURE: &str = include_str!("fixtures/ends/src/lib.rs");
const PACKAGE: &str = "krs-exec-ends-fixture";
const OBSERVER: &str = include_str!("fixtures/ends-observe/src/lib.rs");
const OBSERVER_PACKAGE: &str = "krs-exec-ends-observe-fixture";
const SHADOW_PACKAGE: &str = "krs-exec-ends-shadow-fixture";
const OPEN_PACKAGE: &str = "krs-exec-ends-open-fixture";

/// A definition whose ends may have no end document or be no ends at all: `Opaque` is a total
/// function no equation evaluates, so `quit Opaque(2)` ends with `status` holding an unevaluated
/// application, which has no document; `open a` steps only where `unsure(a)` holds, which only
/// the solver decides at `2`, so a run of `open 2` with no solver budget halts `indeterminate`.
const OPEN: &str = r#"//! Ends with no end document, and runs with no end.

use k::builtin::{Bool, Int, KSequence};
use k::KResult;
use k::Term;

k::sorts! {
    Stmt;
}

#[k::constructors(sort = Stmt, result = KResult)]
pub enum StmtSyntax {
    #[k::syntax("quit {code}")]
    Quit { code: Int },
    #[k::syntax("open {a}")]
    Open { a: Int },
}

#[k::function(total, internal)]
pub fn Opaque(a: Term<Int>) -> Term<Int>;

#[k::function(partial, internal)]
pub fn Unsure(a: Term<Int>) -> Term<Bool>;

#[k::equation]
#[k::requires(Opaque(a) == 1)]
fn unsure_one(Unsure(a): Term<Bool>) -> Term<Bool> {
    true
}

k::rules! {
    for Machine;
    use StmtSyntax::*;

    quit: { k: [Quit(code), ..], status: _ } => { k: [..], status: code };
    #[k::requires(Unsure(a))]
    open: { k: [Open(a), ..], status: _ } => { k: [..], status: 1 };
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub status: Int,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Stmt) -> Self {
        Self { k: k::k![pgm], status: 0 }
    }
}
"#;

/// A definition with a console and a constrained end: `say n` appends `n` to the
/// `stream = "stdout"` cell `output`, and `pick` writes to `status` a value the rule's
/// `ensures` constrains, so the run's end carries a constraint.
const CONSOLE: &str = r#"//! Console output, and an end under a constraint.

use k::builtin::{Int, KSequence, List, list};
use k::KResult;

k::sorts! {
    Stmt;
}

#[k::constructors(sort = Stmt, result = KResult)]
pub enum StmtSyntax {
    #[k::syntax("say {n}")]
    Say { n: Int },
    #[k::syntax("pick")]
    Pick(),
}

k::rules! {
    for Machine;
    use StmtSyntax::*;

    say: { k: [Say(n), ..], output: out } => { k: [..], output: list::concat(out, list::item(n)) };
    #[k::exists(q: Int)]
    #[k::ensures(q > 0)]
    pick: { k: [Pick(), ..], status: _ } => { k: [..], status: q };
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub status: Int,
    #[k::cell(stream = "stdout")]
    pub output: List,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Stmt) -> Self {
        Self { k: k::k![pgm], status: 0, output: list::empty() }
    }
}
"#;
const CONSOLE_PACKAGE: &str = "krs-exec-ends-console-fixture";

/// A package that depends on the fixture and composes its definition, with a rewrite rule of its
/// own at the whole of the spelling of the fixture's rule `finish`
/// (`krs_exec_ends_fixture::finish`, the fixture's crate name and the rule's path), so that the
/// spelling selects both packages' items. The rule has a lower priority than the fixture's,
/// which applies to every `finish(v)`, so a run of `finish(3)` stops at the fixture's rule.
const SHADOW: &str = r"//! The `ends` fixture with a rule at the spelling of its rule `finish`.

pub mod krs_exec_ends_fixture {
    use k::Term;

    #[k::rule(priority = 60)]
    fn finish(k::term![ends::Cmd::Finish { value }]: Term<ends::Stmt>) -> Term<ends::Stmt> {
        ends::Cmd::Done(0)
    }
}
";

/// A definition of `Map` collections keyed by an `Int` (`harts.hart`, by `id`), a `String`
/// (`names.entry`, by `name`) and a constructor (`banks.bank`, by `reg`), and one whose key is
/// unobservable (`ghosts.ghost`, by `gid`), for the pairing of instances by key.
const KEYED: &str = r#"//! `Map` collections keyed by an `Int`, a `String`, a constructor, and an unobservable key.

use k::KResult;
use k::builtin::{Int, KSequence, String};

k::sorts! {
    Reg;
    Stmt;
}

#[k::constructors(sort = Reg, result = KResult)]
#[k::precedence((A, B))]
#[rustfmt::skip]
pub enum Register {
    #[k::syntax("a")] A,
    #[k::syntax("b")] B,
}

#[k::constructors(sort = Stmt, result = KResult)]
#[rustfmt::skip]
pub enum Cmd {
    #[k::syntax("halt")] Halt,
}

#[k::cell]
pub struct Harts {
    #[k::cell(multiplicity = "*", cell_type = "Map", nested)]
    pub hart: Hart,
}

#[k::cell]
pub struct Hart {
    #[k::cell]
    pub id: Int,
    #[k::cell]
    pub pc: Int,
    #[k::cell]
    pub ra: Int,
}

#[k::cell]
pub struct Names {
    #[k::cell(multiplicity = "*", cell_type = "Map", nested)]
    pub entry: Entry,
}

#[k::cell]
pub struct Entry {
    #[k::cell]
    pub name: String,
    #[k::cell]
    pub n: Int,
}

#[k::cell]
pub struct Banks {
    #[k::cell(multiplicity = "*", cell_type = "Map", nested)]
    pub bank: Bank,
}

#[k::cell]
pub struct Bank {
    #[k::cell]
    pub reg: Reg,
    #[k::cell]
    pub value: Int,
}

#[k::cell]
pub struct Ghosts {
    #[k::cell(multiplicity = "*", cell_type = "Map", nested)]
    pub ghost: Ghost,
}

#[k::cell]
pub struct Ghost {
    #[k::cell(unobservable)]
    pub gid: Int,
    #[k::cell]
    pub v: Int,
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell(nested)]
    pub harts: Harts,
    #[k::cell(nested)]
    pub names: Names,
    #[k::cell(nested)]
    pub banks: Banks,
    #[k::cell(nested)]
    pub ghosts: Ghosts,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Stmt) -> Self {
        Self {
            k: k::k![pgm],
            harts: Harts { hart: Hart { id: 0, pc: 0, ra: 0 } },
            names: Names { entry: Entry { name: "", n: 0 } },
            banks: Banks { bank: Bank { reg: Register::A, value: 0 } },
            ghosts: Ghosts { ghost: Ghost { gid: 0, v: 0 } },
        }
    }
}
"#;
const KEYED_PACKAGE: &str = "krs-exec-ends-keyed-fixture";

/// The Cargo manifest of a fixture package named `name`, with `dependencies` and a `[workspace]`
/// table when it stands alone.
fn manifest(name: &str, namespace: &str, dependencies: &str, alone: bool) -> String {
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    let krs_literal = serde_json::to_string(krs.to_str().unwrap()).unwrap();
    format!(
        "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {krs_literal} }}\n{dependencies}\n[package.metadata.krs]\nk-namespace = \"{namespace}\"\n\n[package.metadata.krs.definitions.main]\n{}",
        if alone { "\n[workspace]\n" } else { "" }
    )
}

/// Write a package with `source` and `manifest` in `directory` below `root`; its manifest's path.
fn write_package(root: &Path, directory: &str, source: &str, manifest: &str) -> std::path::PathBuf {
    let project = root.join(directory);
    fs::create_dir_all(project.join("src")).unwrap();
    fs::write(project.join("src/lib.rs"), source).unwrap();
    fs::write(project.join("Cargo.toml"), manifest).unwrap();
    project.join("Cargo.toml")
}

/// The Definition IR `krs emit-k --ir` builds of `package`'s `main` definition, with `extra`
/// arguments, and its compiled stage.
fn emit(manifest: &Path, package: &str, extra: &[&str]) -> (DefinitionIr, CompiledStage) {
    let target = shared_fixture_target();
    let emitted = manifest
        .parent()
        .and_then(Path::parent)
        .unwrap()
        .join(format!("emitted-{package}"));
    let mut process = krs_command!();
    fixture_build_env(&mut process, target.path());
    let output = process
        .current_dir(manifest.parent().unwrap())
        .args(["emit-k", "--ir", "--manifest-path"])
        .arg(manifest)
        .args(["--package", package, "--definition", "main"])
        .args(extra)
        .arg("--output")
        .arg(&emitted)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let definition: DefinitionIr =
        serde_json::from_slice(&fs::read(emitted.join("definition-ir.json")).unwrap()).unwrap();
    let stage = CompiledStage::compile(&definition, &mut Timings::disabled()).unwrap();
    (definition, stage)
}

/// The fixture's Definition IR and compiled stage, built once per test process.
fn compiled() -> &'static (DefinitionIr, CompiledStage) {
    static COMPILED: OnceLock<(DefinitionIr, CompiledStage)> = OnceLock::new();
    COMPILED.get_or_init(|| {
        let temporary = temp_dir();
        let manifest = write_package(
            temporary.path(),
            "language",
            FIXTURE,
            &manifest(PACKAGE, "ORG-KRS-EXEC-ENDS", "", true),
        );
        emit(&manifest, PACKAGE, &[])
    })
}

/// The observer fixture's Definition IR and compiled stage: the package `ends-observe`, which
/// depends on the fixture, composed with the fixture's definition; built once per test process.
fn observer_compiled() -> &'static (DefinitionIr, CompiledStage) {
    static COMPILED: OnceLock<(DefinitionIr, CompiledStage)> = OnceLock::new();
    COMPILED.get_or_init(|| {
        let temporary = temp_dir();
        write_package(
            temporary.path(),
            "language",
            FIXTURE,
            &manifest(PACKAGE, "ORG-KRS-EXEC-ENDS", "", false),
        );
        let manifest = write_package(
            temporary.path(),
            "observe",
            OBSERVER,
            &manifest(
                OBSERVER_PACKAGE,
                "ORG-KRS-EXEC-ENDS-OBSERVE",
                &format!("ends = {{ package = \"{PACKAGE}\", path = \"../language\" }}\n"),
                false,
            ),
        );
        fs::write(
            temporary.path().join("Cargo.toml"),
            "[workspace]\nmembers = [\"language\", \"observe\"]\nresolver = \"3\"\n",
        )
        .unwrap();
        emit(
            &manifest,
            OBSERVER_PACKAGE,
            &["--dependency", &format!("{PACKAGE}:main")],
        )
    })
}

/// The shadow package's Definition IR and compiled stage ([`SHADOW`]), composed with the
/// fixture's definition; built once per test process.
fn shadow_compiled() -> &'static (DefinitionIr, CompiledStage) {
    static COMPILED: OnceLock<(DefinitionIr, CompiledStage)> = OnceLock::new();
    COMPILED.get_or_init(|| {
        let temporary = temp_dir();
        write_package(
            temporary.path(),
            "language",
            FIXTURE,
            &manifest(PACKAGE, "ORG-KRS-EXEC-ENDS", "", false),
        );
        let manifest = write_package(
            temporary.path(),
            "shadow",
            SHADOW,
            &manifest(
                SHADOW_PACKAGE,
                "ORG-KRS-EXEC-ENDS-SHADOW",
                &format!("ends = {{ package = \"{PACKAGE}\", path = \"../language\" }}\n"),
                false,
            ),
        );
        fs::write(
            temporary.path().join("Cargo.toml"),
            "[workspace]\nmembers = [\"language\", \"shadow\"]\nresolver = \"3\"\n",
        )
        .unwrap();
        emit(
            &manifest,
            SHADOW_PACKAGE,
            &["--dependency", &format!("{PACKAGE}:main")],
        )
    })
}

/// The keyed fixture's Definition IR and compiled stage ([`KEYED`]), built once per test process.
fn keyed_compiled() -> &'static (DefinitionIr, CompiledStage) {
    static COMPILED: OnceLock<(DefinitionIr, CompiledStage)> = OnceLock::new();
    COMPILED.get_or_init(|| {
        let temporary = temp_dir();
        let manifest = write_package(
            temporary.path(),
            "keyed",
            KEYED,
            &manifest(KEYED_PACKAGE, "ORG-KRS-EXEC-ENDS-KEYED", "", true),
        );
        emit(&manifest, KEYED_PACKAGE, &[])
    })
}

/// Run `test` on the semantics of `compiled`, on a thread with the stack every `krs-exec`
/// operation needs.
fn with_compiled(
    compiled: fn() -> &'static (DefinitionIr, CompiledStage),
    test: impl FnOnce(&mut Semantics) + Send,
) {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(scope, || {
                let (definition, stage) = compiled();
                let mut semantics = Semantics::from_stage(
                    definition,
                    stage.clone(),
                    None,
                    &mut Timings::disabled(),
                )
                .unwrap();
                test(&mut semantics);
            })
            .unwrap()
            .join()
            .unwrap();
    });
}

/// Run `test` on the fixture's semantics, on a thread with the stack every `krs-exec` operation
/// needs.
fn with_semantics(test: impl FnOnce(&mut Semantics) + Send) {
    with_compiled(compiled, test);
}

fn ctor(semantics: &Semantics, name: &str, fields: Vec<(&str, Value)>) -> Value {
    semantics.values().ctor(name, fields).unwrap()
}

/// The configuration variables of the fixture's reference state, `pgm` the program.
fn variables(semantics: &Semantics, pgm: Value) -> Vec<(&'static str, Value)> {
    let register = |name| ctor(semantics, name, Vec::new());
    let read = |addr: i64| ctor(semantics, "CpuEvent::Read", vec![("addr", addr.into())]);
    vec![
        ("PGM", pgm),
        (
            "REGS",
            Value::map([
                (register("Register::A"), 1.into()),
                (register("Register::B"), 2.into()),
            ]),
        ),
        (
            "F",
            ctor(
                semantics,
                "FlagSet::Flags",
                vec![("zf", false.into()), ("cf", true.into())],
            ),
        ),
        ("PC", 256.into()),
        ("BUS", Value::list([read(1), read(2), read(3)])),
        (
            "MEMORY",
            Value::map([(5.into(), 7.into()), (6.into(), 8.into())]),
        ),
        ("IME", false.into()),
        ("W", 9.into()),
        ("Z", 10.into()),
    ]
}

fn state(semantics: &mut Semantics, variables: Vec<(&str, Value)>) -> krs_exec::State {
    semantics
        .configure(&ConfigInputs {
            variables: variables
                .into_iter()
                .map(|(name, value)| (name.to_owned(), ConfigValue::Value(value)))
                .collect(),
            ..ConfigInputs::default()
        })
        .unwrap()
}

/// The end of the run of depth `depth` from the reference state with program `pgm`.
fn run_end(semantics: &mut Semantics, pgm: Value, depth: Option<u64>) -> Ends {
    let variables = variables(semantics, pgm);
    let state = state(semantics, variables);
    let report = semantics
        .run(
            &state,
            RunOptions {
                depth,
                ..RunOptions::default()
            },
        )
        .unwrap();
    semantics.end_of(&report).unwrap()
}

fn done(semantics: &Semantics, value: i64) -> Value {
    ctor(semantics, "Cmd::Done", vec![("value", value.into())])
}

/// The reference end: the run from the reference state, holding `done(0)`, which no rule
/// rewrites, so it is stuck after 0 steps with the values it was given.
fn reference(semantics: &mut Semantics) -> Ends {
    let pgm = done(semantics, 0);
    run_end(semantics, pgm, None)
}

/// The end document of the reference end, with `edit` applied to its JSON.
fn edited(semantics: &Semantics, ends: &Ends, edit: impl FnOnce(&mut Json)) -> Ends {
    let mut document = semantics.end_document(&ends.ends[0]).unwrap();
    edit(&mut document);
    Ends::one(semantics.read_end(&document).unwrap())
}

fn side<'a>(name: &'a str, ends: &'a Ends) -> Side<'a> {
    Side { name, ends }
}

/// The difference of an expectation `expected` against `actual`, under `comparison`.
fn expectation(
    semantics: &Semantics,
    comparison: &Comparison,
    expected: &Ends,
    actual: &Ends,
) -> Compared {
    semantics
        .check_expectation(
            comparison,
            side("expected", expected),
            side("actual", actual),
        )
        .unwrap()
}

fn differs(compared: Compared) -> krs_exec::Difference {
    match compared {
        Compared::Differs(difference) => *difference,
        other => panic!("expected a difference, got {other:?}"),
    }
}

fn shown(side: &krs_exec::DifferenceSide) -> Json {
    side.value
        .as_ref()
        .map_or(Json::Null, |value| value.document.clone().unwrap())
}

#[test]
fn every_cell_is_listed_by_rust_path_with_its_type_and_observability() {
    with_semantics(|semantics| {
        let cells = semantics.cells();
        let listed = cells
            .iter()
            .map(|cell| {
                (
                    cell.path.as_str(),
                    cell.ty.as_ref().map(ToString::to_string),
                    cell.unobservable,
                )
            })
            .collect::<Vec<_>>();
        let leaf = |ty: &str| Some(ty.to_owned());
        assert_eq!(
            listed,
            [
                ("k", leaf("K"), false),
                ("regs", leaf("Map<Reg, Int>"), false),
                ("f", leaf("Flags"), false),
                ("pc", leaf("Int"), false),
                ("bus", leaf("List<Event>"), false),
                ("memory", leaf("Map<Int, Int>"), false),
                ("cpu", None, false),
                ("cpu.ime", leaf("Bool"), false),
                ("cpu.w", leaf("Int"), true),
                ("z", leaf("Int"), true),
                ("timer", leaf("Int"), false),
                ("threads", None, false),
                ("threads.thread", None, false),
                ("threads.thread.id", leaf("Int"), false),
                ("threads.thread.count", leaf("Int"), false),
                ("objects", None, false),
                ("objects.obj", None, false),
                ("objects.obj.oid", leaf("Int"), false),
                ("procs", None, false),
                ("procs.process", None, false),
                ("procs.process.pid", leaf("Int"), false),
                ("procs.process.ticks", leaf("Int"), false),
                ("mark", None, false),
                ("mark.seen", leaf("Int"), false),
            ]
        );
    });
}

#[test]
fn a_run_end_reads_every_cell_and_its_document_reads_back() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        assert_eq!(ends.incomplete, None);
        let [end] = ends.ends.as_slice() else {
            panic!("one end: {ends:?}");
        };
        assert_eq!(end.class.halt, Halt::Stuck);
        assert_eq!(end.value("pc"), Some(&256.into()));
        assert_eq!(end.value("cpu.w"), Some(&9.into()));
        assert_eq!(end.value("timer"), None);
        let document = semantics.end_document(end).unwrap();
        // The document of a fixed end is a function of the end alone: recorded.
        assert_eq!(
            krs_exec::canonical_text(&document),
            concat!(
                r#"{"cells":{"bus":[{"Read":{"addr":1}},{"Read":{"addr":2}},{"Read":{"addr":3}}],"#,
                r#""cpu":{"ime":false,"w":9},"f":{"Flags":{"cf":true,"zf":false}},"#,
                r#""k":{"$seq":[{"Done":{"value":0}}]},"mark":[],"memory":{"5":7,"6":8},"#,
                r#""objects":{"obj":[{"oid":0}]},"pc":256,"procs":{"process":[{"pid":0,"ticks":0}]},"#,
                r#""regs":{"A":1,"B":2},"threads":{"thread":[{"count":0,"id":0}]},"timer":[],"#,
                r#""z":10},"halt":"stuck"}"#
            )
        );
        assert_eq!(&semantics.read_end(&document).unwrap(), end);
    });
}

#[test]
fn an_end_document_omits_unobservable_cells_and_states_every_compared_one() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let all = Comparison::default();
        // The unobservable cells `z` and `cpu.w` may be left out, or stated with any value.
        let without = edited(semantics, &ends, |document| {
            let cells = document["cells"].as_object_mut().unwrap();
            cells.remove("z");
            cells["cpu"].as_object_mut().unwrap().remove("w");
        });
        assert_eq!(
            expectation(semantics, &all, &without, &ends),
            Compared::Equal
        );
        let other = edited(semantics, &ends, |document| {
            document["cells"]["z"] = json!(-1);
            document["cells"]["cpu"]["w"] = json!(-2);
        });
        assert_eq!(expectation(semantics, &all, &other, &ends), Compared::Equal);
        // A compared cell left out is refused, naming it and its type.
        let missing = edited(semantics, &ends, |document| {
            document["cells"].as_object_mut().unwrap().remove("pc");
        });
        let error = semantics
            .check_expectation(&all, side("expected", &missing), side("actual", &ends))
            .unwrap_err();
        assert_eq!(
            error,
            EndError::MissingCell {
                side: "expected".to_owned(),
                path: "pc".to_owned(),
                what: "Int".to_owned(),
            }
        );
        assert_eq!(
            error.to_string(),
            "the expected end does not state the compared cell `pc` (Int)"
        );
        // So is an instance's compared cell.
        let instance = edited(semantics, &ends, |document| {
            document["cells"]["threads"]["thread"][0]
                .as_object_mut()
                .unwrap()
                .remove("count");
        });
        assert!(matches!(
            semantics.check_expectation(&all, side("expected", &instance), side("actual", &ends)),
            Err(EndError::MissingCell { path, .. }) if path == "threads.thread[0].count"
        ));
        // Narrowed to `pc`, an end that states `pc` alone is enough.
        let narrowed = Comparison {
            compare: Some(vec!["pc".to_owned()]),
            ..Comparison::default()
        };
        let pc = Ends::one(
            semantics
                .read_end(&json!({"halt": "stuck", "cells": {"pc": 256}}))
                .unwrap(),
        );
        assert_eq!(
            expectation(semantics, &narrowed, &pc, &ends),
            Compared::Equal
        );
    });
}

#[test]
fn unknown_and_unobservable_cells_are_refused() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let error = semantics
            .read_end(&json!({"halt": "stuck", "cells": {"cpu": {"bogus": 1}}}))
            .unwrap_err();
        assert_eq!(
            error,
            EndError::UnknownCell {
                path: "cpu.bogus".to_owned(),
                known: vec!["cpu.ime".to_owned(), "cpu.w".to_owned()],
            }
        );
        // A value is decoded at its cell's type.
        assert!(matches!(
            semantics.read_end(&json!({"halt": "stuck", "cells": {"pc": "x"}})),
            Err(EndError::Document { position, .. }) if position == "cells.pc"
        ));
        // A halt that is no end, and a rule outside a stopped end, are refused.
        assert!(semantics.read_end(&json!({"halt": "timeout"})).is_err());
        assert!(
            semantics
                .read_end(&json!({"halt": "stuck", "rule": "toss_heads"}))
                .is_err()
        );
        assert!(semantics.read_end(&json!({"halt": "stopped"})).is_err());
        let compare = |paths: &[&str]| {
            semantics.compare_ends(
                &Comparison {
                    compare: Some(paths.iter().map(|path| (*path).to_owned()).collect()),
                    ..Comparison::default()
                },
                side("left", &ends),
                side("right", &ends),
            )
        };
        assert!(matches!(
            compare(&["nope"]),
            Err(EndError::UnknownCell { path, known }) if path == "nope" && known.contains(&"threads.thread.count".to_owned())
        ));
        // Narrowing to an unobservable cell, or into one, is refused.
        for path in ["z", "cpu.w"] {
            assert_eq!(
                compare(&[path]),
                Err(EndError::Unobservable {
                    path: path.to_owned()
                })
            );
        }
        // A group names its observable leaves.
        let other = edited(semantics, &ends, |document| {
            document["cells"]["cpu"]["ime"] = json!(true);
        });
        let difference = differs(
            semantics
                .compare_ends(
                    &Comparison {
                        compare: Some(vec!["cpu".to_owned()]),
                        ..Comparison::default()
                    },
                    side("left", &ends),
                    side("right", &other),
                )
                .unwrap(),
        );
        assert_eq!(difference.compared, ["cpu.ime"]);
        assert_eq!(difference.path.as_deref(), Some("cpu.ime"));
        assert!(difference.not_compared.contains(&"cpu.w".to_owned()));
        assert!(difference.not_compared.contains(&"pc".to_owned()));
    });
}

#[test]
fn a_difference_names_the_rust_path_and_both_canonical_documents() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let all = Comparison::default();
        let at = |edit: &dyn Fn(&mut Json)| {
            let expected = edited(semantics, &ends, edit);
            differs(expectation(semantics, &all, &expected, &ends))
        };
        let difference = at(&|document| document["cells"]["f"]["Flags"]["zf"] = json!(true));
        assert_eq!(difference.at, DifferenceAt::Cell);
        assert_eq!(difference.cell.as_deref(), Some("f"));
        // A constructor's field is named with the constructor, as the value's document names
        // the position.
        assert_eq!(difference.path.as_deref(), Some("f.Flags.zf"));
        assert_eq!(difference.segments, [".Flags.zf"]);
        assert_eq!(shown(&difference.left), json!(true));
        assert_eq!(shown(&difference.right), json!(false));
        assert!(difference.also_differ.is_empty());

        let difference = at(&|document| {
            document["cells"]["bus"][2] = json!({"Write": {"addr": 3, "value": 4}});
        });
        assert_eq!(difference.path.as_deref(), Some("bus[2]"));
        assert_eq!(
            shown(&difference.left),
            json!({"Write": {"addr": 3, "value": 4}})
        );
        assert_eq!(shown(&difference.right), json!({"Read": {"addr": 3}}));
        let difference = at(&|document| {
            document["cells"]["bus"][0] = json!({"Read": {"addr": 9}});
        });
        assert_eq!(difference.path.as_deref(), Some("bus[0].Read.addr"));
        assert_eq!(difference.segments, ["[0]", ".Read.addr"]);
        assert_eq!(
            (shown(&difference.left), shown(&difference.right)),
            (json!(9), json!(1))
        );

        let difference = at(&|document| document["cells"]["memory"]["5"] = json!(70));
        assert_eq!(difference.path.as_deref(), Some("memory[5]"));
        assert_eq!(shown(&difference.left), json!(70));
        assert_eq!(shown(&difference.right), json!(7));

        // A key one side lacks shows null there.
        let difference = at(&|document| document["cells"]["regs"]["C"] = json!(3));
        assert_eq!(difference.path.as_deref(), Some(r#"regs["C"]"#));
        assert_eq!(shown(&difference.left), json!(3));
        assert_eq!(difference.right.value, None);

        let difference = at(&|document| document["cells"]["regs"]["B"] = json!(20));
        assert_eq!(difference.path.as_deref(), Some(r#"regs["B"]"#));

        // The first compared cell in declaration order, and every other that differs.
        let difference = at(&|document| {
            document["cells"]["memory"]["6"] = json!(80);
            document["cells"]["pc"] = json!(257);
            document["cells"]["z"] = json!(0);
        });
        assert_eq!(difference.path.as_deref(), Some("pc"));
        assert_eq!(difference.also_differ, ["memory"]);

        // An optional cell present on one side only; an instance of a `List` collection.
        let difference = at(&|document| document["cells"]["timer"] = json!([3]));
        assert_eq!(difference.path.as_deref(), Some("timer"));
        assert_eq!(shown(&difference.left), json!([3]));
        assert_eq!(shown(&difference.right), json!([]));
        let difference = at(&|document| {
            document["cells"]["threads"]["thread"][0]["count"] = json!(1);
        });
        assert_eq!(difference.path.as_deref(), Some("threads.thread[0].count"));
        let difference = at(&|document| {
            document["cells"]["threads"]["thread"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id": 1, "count": 0}));
        });
        assert_eq!(difference.path.as_deref(), Some("threads.thread[1]"));
        assert_eq!(shown(&difference.left), json!({"count": 0, "id": 1}));
        assert_eq!(difference.right.value, None);

        // A `Set` collection's instances are a set: their order in a document is no difference,
        // and the difference is the first instance, by canonical text, one side holds alone.
        let two = |first: i64, second: i64| {
            edited(semantics, &ends, |document| {
                document["cells"]["objects"]["obj"] = json!([{"oid": first}, {"oid": second}]);
            })
        };
        assert_eq!(two(2, 0), two(0, 2));
        let difference = differs(expectation(semantics, &all, &two(2, 0), &ends));
        assert_eq!(difference.cell.as_deref(), Some("objects.obj"));
        assert_eq!(
            difference.path.as_deref(),
            Some(r#"objects.obj{{"oid":2}}"#)
        );
        assert_eq!(shown(&difference.left), json!({"oid": 2}));
        assert_eq!(difference.right.value, None);

        // The class comes first.
        let difference = at(&|document| {
            document["halt"] = json!("stopped");
            document["rule"] = json!("crate::finish");
            document["cells"]["pc"] = json!(1);
        });
        assert_eq!(difference.at, DifferenceAt::Class);
        assert_eq!(difference.path, None);
        assert_eq!(difference.left.class.halt, Halt::Stopped);
        assert_eq!(difference.right.class.halt, Halt::Stuck);
        assert_eq!(difference.also_differ, ["pc"]);
    });
}

#[test]
fn the_difference_document_has_the_format_krs_difference_3() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let expected = edited(semantics, &ends, |document| {
            document["cells"]["f"]["Flags"]["zf"] = json!(true);
        });
        let difference = differs(expectation(
            semantics,
            &Comparison {
                compare: Some(vec!["f".to_owned(), "pc".to_owned()]),
                ..Comparison::default()
            },
            &expected,
            &ends,
        ));
        assert_eq!(difference.format, DIFFERENCE_FORMAT);
        let not_compared = [
            "k",
            "regs",
            "bus",
            "memory",
            "cpu.ime",
            "cpu.w",
            "z",
            "timer",
            "threads.thread.id",
            "threads.thread.count",
            "objects.obj.oid",
            "procs.process.pid",
            "procs.process.ticks",
            "mark.seen",
        ];
        assert_eq!(
            serde_json::to_value(&difference).unwrap(),
            json!({
                "format": "krs-difference/3",
                "at": "cell",
                "cell": "f",
                "path": "f.Flags.zf",
                "segments": [".Flags.zf"],
                "outside": "actual",
                "also_differ": [],
                "compared": ["f", "pc"],
                "not_compared": not_compared,
                "views": {},
                "left": {
                    "name": "expected",
                    "ends": 1,
                    "complete": true,
                    "class": {"halt": "stuck"},
                    "value": {"rendering": "document", "document": true, "truncated": false, "offset": 0},
                },
                "right": {
                    "name": "actual",
                    "ends": 1,
                    "complete": true,
                    "class": {"halt": "stuck"},
                    "value": {"rendering": "document", "document": false, "truncated": false, "offset": 0},
                },
            })
        );
    });
}

#[test]
fn sets_of_ends_meet_an_expectation_at_every_end_and_differ_by_the_pair_rule() {
    with_semantics(|semantics| {
        let toss = ctor(semantics, "Cmd::Toss", vec![("value", 0.into())]);
        let variables = variables(semantics, toss);
        let state = state(semantics, variables);
        let options = SearchOptions {
            mode: SearchMode::Final,
            ..SearchOptions::default()
        };
        let report = semantics.search(&state, options).unwrap();
        let search = semantics.ends_of(&report, &options).unwrap();
        assert_eq!(search.incomplete, None);
        let mut ks = search
            .ends
            .iter()
            .map(|end| (end.class.halt, end.value("k").cloned()))
            .collect::<Vec<_>>();
        ks.sort_by_key(|(_, k)| format!("{k:?}"));
        assert_eq!(
            ks,
            [
                (Halt::Stuck, Some(Value::seq([done(semantics, 0)]))),
                (Halt::Stuck, Some(Value::seq([done(semantics, 1)]))),
            ]
        );
        let all = Comparison::default();
        let stuck = |edit: &dyn Fn(&mut Json)| {
            let ends = Ends::one(search.ends[0].clone());
            edited(semantics, &ends, |document| {
                document["cells"]["k"] = json!({"$seq": [{"Done": {"value": 1}}]});
                edit(document);
            })
        };
        // An expectation is met only when every end agrees with it.
        let heads = stuck(&|_| {});
        let difference = differs(expectation(semantics, &all, &heads, &search));
        assert_eq!(difference.path.as_deref(), Some("k[0].Done.value"));
        assert_eq!(difference.outside, "actual");
        assert_eq!(shown(&difference.left), json!(1));
        assert_eq!(shown(&difference.right), json!(0));
        assert_eq!(difference.right.ends, 2);
        let pc = Comparison {
            compare: Some(vec!["pc".to_owned()]),
            ..Comparison::default()
        };
        assert_eq!(
            expectation(semantics, &pc, &heads, &search),
            Compared::Equal
        );
        // The disagreeing end reported is a function of the set of ends, not of their order.
        let nowhere = stuck(&|document| document["cells"]["pc"] = json!(99));
        let reversed = Ends {
            ends: search.ends.iter().rev().cloned().collect(),
            incomplete: None,
        };
        assert_eq!(
            expectation(semantics, &all, &nowhere, &search),
            expectation(semantics, &all, &nowhere, &reversed)
        );
        // An expectation every end meets, of an incomplete set, is inconclusive.
        let partial = Ends {
            ends: search.ends.clone(),
            incomplete: Some("cut".to_owned()),
        };
        assert!(matches!(
            expectation(semantics, &pc, &heads, &partial),
            Compared::Inconclusive(reason) if reason.contains("cut")
        ));

        // Sets: equal when the sets of projected ends are.
        let compare = |comparison: &Comparison, left: &Ends, right: &Ends| {
            semantics
                .compare_ends(comparison, side("left", left), side("right", right))
                .unwrap()
        };
        assert_eq!(compare(&all, &search, &search), Compared::Equal);
        assert_eq!(compare(&pc, &search, &heads), Compared::Equal);
        // The end of the left set outside the right one, when the right one is complete.
        let difference = differs(compare(&all, &search, &heads));
        assert_eq!(difference.outside, "left");
        assert_eq!(difference.path.as_deref(), Some("k[0].Done.value"));
        assert_eq!(shown(&difference.left), json!(0));
        let unknown = Ends {
            ends: heads.ends.clone(),
            incomplete: Some("cut".to_owned()),
        };
        assert!(matches!(
            compare(&all, &search, &unknown),
            Compared::Inconclusive(_)
        ));
        // An end of the right set outside the left one, paired with its nearest end there.
        let far = stuck(&|document| document["cells"]["pc"] = json!(99));
        let difference = differs(compare(&all, &search, &far));
        assert_eq!(difference.outside, "right");
        assert_eq!(difference.path.as_deref(), Some("pc"));
        assert!(difference.also_differ.is_empty(), "{difference:?}");
        assert_eq!(shown(&difference.left), json!(256));
        assert_eq!(shown(&difference.right), json!(99));
        assert_eq!(difference.left.ends, 2);
    });
}

#[test]
fn an_inconclusive_run_has_no_end_to_compare() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let pgm = done(semantics, 0);
        let variables = variables(semantics, pgm);
        let state = state(semantics, variables);
        let mut report = semantics
            .run(
                &state,
                RunOptions {
                    depth: Some(0),
                    ..RunOptions::default()
                },
            )
            .unwrap();
        report.halt = Halt::Timeout;
        let none = semantics.end_of(&report).unwrap();
        assert!(none.ends.is_empty());
        assert!(none.incomplete.as_deref().unwrap().contains("timeout"));
        let all = Comparison::default();
        for compared in [
            expectation(semantics, &all, &ends, &none),
            semantics
                .compare_ends(&all, side("left", &ends), side("right", &none))
                .unwrap(),
        ] {
            assert!(
                matches!(&compared, Compared::Inconclusive(reason) if reason.contains("timeout")),
                "{compared:?}"
            );
        }
        // Every inconclusive halt is no end, so the expectation finds none, and says so rather
        // than that every end agrees.
        for halt in [
            Halt::Indeterminate,
            Halt::Timeout,
            Halt::Interrupted,
            Halt::UnsupportedHook,
            Halt::SimplificationError,
        ] {
            report.halt = halt;
            let none = semantics.end_of(&report).unwrap();
            assert_eq!(
                expectation(semantics, &all, &ends, &none),
                Compared::Inconclusive(format!(
                    "the actual side has no end: the run halted `{}`, which is no end of the definition",
                    halt.as_str()
                ))
            );
        }
        // A stopped end that does not name its rule cannot be compared on its class.
        let mut unnamed: End = ends.ends[0].clone();
        unnamed.class.halt = Halt::Stopped;
        assert!(matches!(
            expectation(semantics, &all, &ends, &Ends::one(unnamed)),
            Compared::Inconclusive(_)
        ));
    });
}

/// A `depth-bound` end is where a step budget ended the run, which took no step from it and the
/// definition may take further: against an expectation it is no end, so a run that reaches its
/// bound is inconclusive, whatever its cells hold and whether or not its state has a successor, and
/// an expectation of a `depth-bound` end, which no end could meet, is refused, naming the
/// stop-count form that states a point of a run.
#[test]
fn a_depth_bound_end_is_no_end_an_expectation_meets() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let all = Comparison::default();
        // The run of depth 0 holds the reference end's cells, and `done(0)` has no rule, but the
        // run took no step from it, so it is not known to have ended.
        let pgm = done(semantics, 0);
        let bounded = run_end(semantics, pgm, Some(0));
        assert_eq!(bounded.ends[0].class.halt, Halt::DepthBound);
        assert_eq!(bounded.ends[0].cells, ends.ends[0].cells);
        assert_eq!(bounded.reached().ends, []);
        let reason = "the actual side has no end: a step budget ended the run at a \
                      `depth-bound` state, from which it took no step, so the state is not \
                      known to be an end of the definition: it may go on from there";
        assert_eq!(
            expectation(semantics, &all, &ends, &bounded),
            Compared::Inconclusive(reason.to_owned())
        );
        // Not even an end that differs from the expectation is unmet.
        let other = edited(semantics, &ends, |document| {
            document["cells"]["pc"] = json!(1);
        });
        assert!(matches!(
            expectation(semantics, &all, &other, &bounded),
            Compared::Inconclusive(_)
        ));
        // Beside an end the definition reaches, a `depth-bound` one leaves the set incomplete.
        let both = Ends {
            ends: vec![ends.ends[0].clone(), bounded.ends[0].clone()],
            incomplete: None,
        };
        assert!(matches!(
            expectation(semantics, &all, &ends, &both),
            Compared::Inconclusive(reason) if reason.starts_with("every end the actual side has meets")
        ));
        assert_eq!(ends.reached().as_ref(), &ends);
        // An expected end is never `depth-bound`: reading one as an expectation is refused, and
        // the check refuses one it is handed.
        let error = semantics
            .check_expectation(&all, side("expected", &bounded), side("actual", &ends))
            .unwrap_err();
        assert!(matches!(error, EndError::State(_)), "{error:?}");
        let refused = semantics
            .expectation(
                &json!({"halt": "depth-bound", "compare": ["pc"], "cells": {"pc": 256}}),
                None,
                &mut NoFiles,
            )
            .unwrap_err()
            .to_string();
        assert!(
            refused.contains("`expect.halt`: an expected end is never `depth-bound`")
                && refused.contains("stop_count = N")
                && refused.contains(r#"halt = "stopped", rule = "crate::machine::boundary""#)
                && refused.contains("`rule` names the one item the run stopped at")
                && refused.contains("stopped after S steps, before `crate::machine::boundary`")
                && refused.contains("`depth` may stay in `run` beside the stop as a backstop")
                && refused.contains("to find N, run the case without its `expect` table"),
            "{refused}"
        );
    });
}

fn sort(name: &str) -> Sort {
    Sort::Application {
        name: name.to_owned(),
        arguments: Vec::new(),
    }
}

fn variable(name: &str, sort_name: &str) -> Pattern {
    Pattern::Variable(Variable {
        kind: VariableKind::Element,
        name: format!("Var{name}"),
        sort: sort(sort_name),
    })
}

/// `OnlyZero(1)` unevaluated, as a state may hold an application: a ground part with no document.
fn only_zero_of_one(semantics: &Semantics) -> Pattern {
    let name = semantics
        .definition_kore()
        .split("symbol ")
        .skip(1)
        .filter_map(|declaration| declaration.split('{').next())
        .find(|name| name.to_ascii_lowercase().ends_with("onlyzero"))
        .expect("the symbol of `OnlyZero`");
    Pattern::Application {
        symbol: Symbol {
            name: name.to_owned(),
            sort_parameters: Vec::new(),
        },
        arguments: vec![Pattern::DomainValue {
            sort: sort("SortInt"),
            value: KoreString::from("1"),
        }],
    }
}

/// Replace the content of the first cell application `symbol` in `pattern` by `content`.
fn replace_cell(pattern: &mut Pattern, symbol: &str, content: &Pattern) -> bool {
    match pattern {
        Pattern::Application {
            symbol: head,
            arguments,
        }
        | Pattern::AssociativeApplication {
            symbol: head,
            arguments,
            ..
        } => {
            if head.name == symbol {
                arguments[0] = content.clone();
                return true;
            }
            arguments
                .iter_mut()
                .any(|argument| replace_cell(argument, symbol, content))
        }
        _ => false,
    }
}

/// A run's report with its state replaced by `state`, for a state no run of the fixture reaches.
fn reported(
    semantics: &mut Semantics,
    replace: impl FnOnce(Pattern) -> Pattern,
) -> krs_exec::RunReport {
    let pgm = done(semantics, 0);
    let variables = variables(semantics, pgm);
    let start = state(semantics, variables);
    let mut report = semantics.run(&start, RunOptions::default()).unwrap();
    report.state = semantics
        .term(replace(report.state.kore().clone()))
        .unwrap();
    report
}

#[test]
fn a_stopped_end_names_a_rewrite_rule_of_the_definition() {
    with_semantics(|semantics| {
        let finish = ctor(semantics, "Cmd::Finish", vec![("value", 3.into())]);
        let variables = variables(semantics, finish);
        let state = state(semantics, variables);
        let report = semantics
            .run(
                &state,
                RunOptions {
                    stop: StopRules {
                        // The default label of the rule `finish`: the namespace, then the item.
                        after: vec!["org_krs_exec_ends--finish".to_owned()],
                        ..StopRules::default()
                    }
                    .into(),
                    ..RunOptions::default()
                },
            )
            .unwrap();
        let stopped = semantics.end_of(&report).unwrap();
        let [end] = stopped.ends.as_slice() else {
            panic!("one end: {stopped:?}");
        };
        assert_eq!(
            end.class,
            EndClass {
                halt: Halt::Stopped,
                rule: Some("crate::finish".to_owned()),
                declared: None,
            }
        );
        assert_eq!(end.value("k"), Some(&Value::seq([done(semantics, 3)])));
        // The document names the rule as the stop flags do.
        let document = semantics.end_document(end).unwrap();
        assert_eq!(document["rule"], json!("crate::finish"));
        assert_eq!(&semantics.read_end(&document).unwrap(), end);
        let all = Comparison::default();
        let same = Ends::one(semantics.read_end(&document).unwrap());
        assert_eq!(
            expectation(semantics, &all, &same, &stopped),
            Compared::Equal
        );
        // Any name a stop accepts names the class: the item's K label reads as the item.
        let labelled = edited(semantics, &stopped, |document| {
            document["rule"] = json!("org_krs_exec_ends--finish");
        });
        assert_eq!(labelled.ends[0].class, end.class);
        assert_eq!(
            expectation(semantics, &all, &labelled, &stopped),
            Compared::Equal
        );
        // Another rewrite rule of the definition is another class.
        let other = edited(semantics, &stopped, |document| {
            document["rule"] = json!("crate::toss_heads");
        });
        let difference = differs(expectation(semantics, &all, &other, &stopped));
        assert_eq!(difference.at, DifferenceAt::Class);
        assert_eq!(
            difference.left.class.rule.as_deref(),
            Some("crate::toss_heads")
        );
        assert_eq!(
            difference.right.class.rule.as_deref(),
            Some("crate::finish")
        );
        // A name no stop accepts is refused, not compared: a rule the definition does not have
        // stops none of its runs; a bare path is a K label, which `finish` is not; and the main
        // package's items are named with `crate::`, as Rust names them inside the crate.
        let refused = |rule: &str| {
            let mut document = document.clone();
            document["rule"] = json!(rule);
            match semantics.read_end(&document) {
                Err(EndError::Document { position, message }) => {
                    assert_eq!(position, "rule");
                    message
                }
                other => panic!("`{rule}` is refused: {other:?}"),
            }
        };
        assert_eq!(refused("finsh"), "no rewrite rule has label `finsh`");
        assert_eq!(
            refused("finish"),
            "no rewrite rule has label `finish`; did you mean `crate::finish`?"
        );
        let message = refused("krs_exec_ends_fixture::finish");
        assert!(
            message.starts_with(
                "no rewrite rule is written by KRS item `krs_exec_ends_fixture::finish`"
            ),
            "{message}"
        );
    });
}

/// A stopped end's class is computed from the stop rule's identity: where the item's spelling
/// also selects another package's item, the class names it by a label, which reads back as the
/// item, and the other item is another class.
#[test]
fn a_stopped_end_names_a_dependency_item_its_spelling_does_not_name_alone() {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(scope, || {
                let (definition, compiled) = shadow_compiled();
                let semantics = &mut Semantics::from_stage(
                    definition,
                    compiled.clone(),
                    None,
                    &mut Timings::disabled(),
                )
                .unwrap();
                let finish = ctor(semantics, "Cmd::Finish", vec![("value", 3.into())]);
                let variables = variables(semantics, finish);
                let state = state(semantics, variables);
                let report = semantics
                    .run(
                        &state,
                        RunOptions {
                            stop: StopRules {
                                after: vec!["org_krs_exec_ends--finish".to_owned()],
                                ..StopRules::default()
                            }
                            .into(),
                            ..RunOptions::default()
                        },
                    )
                    .unwrap();
                // The report spells the item with its crate, which names the shadow's item too.
                let rule = report.stop.as_ref().and_then(|stop| stop.rule.as_ref());
                assert_eq!(
                    rule.and_then(|rule| rule.item.as_deref()),
                    Some("krs_exec_ends_fixture::finish")
                );
                let stopped = semantics.end_of(&report).unwrap();
                let [end] = stopped.ends.as_slice() else {
                    panic!("one end: {stopped:?}");
                };
                assert_eq!(
                    end.class,
                    EndClass {
                        halt: Halt::Stopped,
                        rule: Some("org_krs_exec_ends--finish".to_owned()),
                        declared: None,
                    }
                );
                let document = semantics.end_document(end).unwrap();
                assert_eq!(document["rule"], json!("org_krs_exec_ends--finish"));
                assert_eq!(&semantics.read_end(&document).unwrap(), end);
                // The spelling selects both items, so it names no class.
                let mut ambiguous = document.clone();
                ambiguous["rule"] = json!("krs_exec_ends_fixture::finish");
                assert!(
                    matches!(
                        semantics.read_end(&ambiguous),
                        Err(EndError::Document { ref position, .. }) if position == "rule"
                    ),
                    "{:?}",
                    semantics.read_end(&ambiguous)
                );
                // The shadow's item at that path is another class, named with `crate::`.
                let shadowed = edited(semantics, &stopped, |document| {
                    document["rule"] = json!("crate::krs_exec_ends_fixture::finish");
                });
                assert_eq!(
                    shadowed.ends[0].class.rule.as_deref(),
                    Some("crate::krs_exec_ends_fixture::finish")
                );
                let difference = differs(expectation(
                    semantics,
                    &Comparison::default(),
                    &shadowed,
                    &stopped,
                ));
                assert_eq!(difference.at, DifferenceAt::Class);
            })
            .unwrap()
            .join()
            .unwrap();
    });
}

#[test]
fn an_undefined_end_has_no_cells() {
    with_semantics(|semantics| {
        let reference = reference(semantics);
        let pgm = done(semantics, 0);
        let mut variables = variables(semantics, pgm);
        variables[3].1 = semantics
            .values()
            .call("OnlyZero", [("n", 1.into())])
            .unwrap();
        let state = state(semantics, variables);
        let report = semantics.run(&state, RunOptions::default()).unwrap();
        assert_eq!(report.halt, Halt::Undefined);
        let undefined = semantics.end_of(&report).unwrap();
        let end = End {
            class: EndClass {
                halt: Halt::Undefined,
                rule: None,
                declared: None,
            },
            cells: EndCells::default(),
        };
        assert_eq!(undefined, Ends::one(end.clone()));
        let document = semantics.end_document(&end).unwrap();
        assert_eq!(document, json!({"halt": "undefined"}));
        assert_eq!(semantics.read_end(&document).unwrap(), end);
        assert!(
            semantics
                .read_end(&json!({"halt": "undefined", "cells": {"pc": 1}}))
                .is_err()
        );
        let all = Comparison::default();
        assert_eq!(
            expectation(semantics, &all, &undefined, &undefined),
            Compared::Equal
        );
        let difference = differs(
            semantics
                .compare_ends(&all, side("left", &reference), side("right", &undefined))
                .unwrap(),
        );
        assert_eq!(difference.at, DifferenceAt::Class);
        assert!(difference.also_differ.is_empty());
        assert_eq!(difference.right.class.halt, Halt::Undefined);
    });
}

#[test]
fn a_search_classifies_its_ends_by_its_bound_and_reads_bottom_and_constraints() {
    with_semantics(|semantics| {
        let toss = ctor(semantics, "Cmd::Toss", vec![("value", 0.into())]);
        let variables = variables(semantics, toss.clone());
        let state = state(semantics, variables);
        let bounded = |semantics: &mut Semantics, depth| {
            let options = SearchOptions {
                mode: SearchMode::Final,
                depth: Some(depth),
                ..SearchOptions::default()
            };
            let report = semantics.search(&state, options).unwrap();
            semantics.ends_of(&report, &options).unwrap()
        };
        // At the bound, a solution is `depth-bound`, as a run that reaches its bound is.
        let at_zero = bounded(semantics, 0);
        let [end] = at_zero.ends.as_slice() else {
            panic!("one end: {at_zero:?}");
        };
        assert_eq!(end.class.halt, Halt::DepthBound);
        assert_eq!(end.value("k"), Some(&Value::seq([toss])));
        let at_one = bounded(semantics, 1);
        assert_eq!(at_one.ends.len(), 2, "{at_one:?}");
        assert!(
            at_one
                .ends
                .iter()
                .all(|end| end.class.halt == Halt::DepthBound)
        );

        let final_state = SearchOptions {
            mode: SearchMode::Final,
            ..SearchOptions::default()
        };
        let top = sort("SortGeneratedTopCell");
        let solutions = |semantics: &Semantics, state: Pattern| SearchReport {
            complete: true,
            solutions: vec![Solution {
                state: semantics.term(state).unwrap(),
                depth: 1,
                trace: Vec::new(),
            }],
            log: Vec::new(),
            implementation_chosen_values: Vec::new(),
            readings: Vec::new(),
            open_points: Vec::new(),
            open_together: Vec::new(),
            reading_mode: None,
        };
        // A `\bottom` solution is an undefined end.
        let bottom = solutions(semantics, Pattern::Bottom { sort: top.clone() });
        assert_eq!(
            semantics.ends_of(&bottom, &final_state).unwrap(),
            Ends::one(End {
                class: EndClass {
                    halt: Halt::Undefined,
                    rule: None,
                    declared: None,
                },
                cells: EndCells::default(),
            })
        );
        // A constrained state is no end, of a run or of a search.
        let constrain = |configuration: Pattern| Pattern::And {
            sort: top.clone(),
            arguments: vec![
                configuration,
                Pattern::Equals {
                    operand_sort: Box::new(sort("SortInt")),
                    result_sort: top.clone(),
                    left: Box::new(variable("X", "SortInt")),
                    right: Box::new(variable("Y", "SortInt")),
                },
            ],
        };
        let report = reported(semantics, constrain);
        let none = semantics.end_of(&report).unwrap();
        assert!(none.ends.is_empty());
        assert!(
            none.incomplete.as_deref().unwrap().contains("constraint"),
            "{none:?}"
        );
        let search = solutions(semantics, report.state.kore().clone());
        let none = semantics.ends_of(&search, &final_state).unwrap();
        assert!(none.ends.is_empty());
        assert!(
            none.incomplete.as_deref().unwrap().contains("constraint"),
            "{none:?}"
        );
    });
}

#[test]
fn map_collections_and_optional_groups_are_read_and_compared() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let all = Comparison::default();
        // The run's `Map` collection holds its instance beside the instance's key cell: it reads
        // as the one instance.
        let document = semantics.end_document(&ends.ends[0]).unwrap();
        assert_eq!(
            document["cells"]["procs"],
            json!({"process": [{"pid": 0, "ticks": 0}]})
        );
        assert_eq!(document["cells"]["mark"], json!([]));
        // Its instances are a map from key to instance: their order in a document is no
        // difference, and an instance at a key the other side lacks is named by its key.
        let two = |first: i64, second: i64| {
            edited(semantics, &ends, |document| {
                document["cells"]["procs"]["process"] =
                    json!([{"pid": first, "ticks": 0}, {"pid": second, "ticks": 0}]);
            })
        };
        assert_eq!(two(1, 0), two(0, 1));
        let difference = differs(expectation(semantics, &all, &two(1, 0), &ends));
        assert_eq!(difference.cell.as_deref(), Some("procs.process[1]"));
        assert_eq!(difference.path.as_deref(), Some("procs.process[1]"));
        assert_eq!(shown(&difference.left), json!({"pid": 1, "ticks": 0}));
        assert_eq!(difference.right.value, None);
        // An instance at a key both sides hold is compared cell by cell.
        let ticked = edited(semantics, &ends, |document| {
            document["cells"]["procs"]["process"] = json!([{"pid": 0, "ticks": 4}]);
        });
        let difference = differs(expectation(semantics, &all, &ticked, &ends));
        assert_eq!(difference.path.as_deref(), Some("procs.process[0].ticks"));
        assert_eq!(
            (shown(&difference.left), shown(&difference.right)),
            (json!(4), json!(0))
        );

        // An optional group present on one side only, and on both.
        let marked = |seen: i64| {
            edited(semantics, &ends, |document| {
                document["cells"]["mark"] = json!([{"seen": seen}]);
            })
        };
        let difference = differs(expectation(semantics, &all, &marked(1), &ends));
        assert_eq!(difference.path.as_deref(), Some("mark"));
        assert_eq!(shown(&difference.left), json!([{"seen": 1}]));
        assert_eq!(shown(&difference.right), json!([]));
        let difference = differs(
            semantics
                .compare_ends(&all, side("left", &marked(1)), side("right", &marked(2)))
                .unwrap(),
        );
        assert_eq!(difference.path.as_deref(), Some("mark.seen"));
        assert_eq!(
            (shown(&difference.left), shown(&difference.right)),
            (json!(1), json!(2))
        );

        // A compared cell missing inside a present optional group is refused.
        let missing = edited(semantics, &ends, |document| {
            document["cells"]["mark"] = json!([{}]);
        });
        assert_eq!(
            semantics.check_expectation(&all, side("expected", &missing), side("actual", &ends)),
            Err(EndError::MissingCell {
                side: "expected".to_owned(),
                path: "mark.seen".to_owned(),
                what: "Int".to_owned(),
            })
        );
        // An instance of a set collection is named by its content, which a set's instance is
        // known by, not by where the document wrote it.
        let incomplete = edited(semantics, &ends, |document| {
            document["cells"]["objects"]["obj"] = json!([{"oid": 5}, {}]);
        });
        assert!(matches!(
            semantics.check_expectation(&all, side("expected", &incomplete), side("actual", &ends)),
            Err(EndError::MissingCell { path, .. }) if path == "objects.obj{{}}.oid"
        ));
    });
}

/// The keyed fixture's end document holding `cells` beside an empty `ghosts`, read as an end.
fn keyed_end(semantics: &Semantics, mut cells: Json) -> Ends {
    cells["k"] = json!({"$seq": []});
    for (cell, collection) in [("harts", "hart"), ("names", "entry"), ("banks", "bank")] {
        if cells.get(cell).is_none() {
            cells[cell] = json!({ collection: [] });
        }
    }
    cells["ghosts"] = json!({"ghost": []});
    Ends::one(
        semantics
            .read_end(&json!({"halt": "stuck", "cells": cells}))
            .unwrap(),
    )
}

/// Harts `1`, `2` and `3` at `pc` `10`, `pc2` and `30`, every `ra` `0`.
fn harts(pc2: i64) -> Json {
    json!({"hart": [
        {"id": 1, "pc": 10, "ra": 0},
        {"id": 2, "pc": pc2, "ra": 0},
        {"id": 3, "pc": 30, "ra": 0},
    ]})
}

/// Every cell of the keyed fixture but the collection whose key is unobservable.
fn keyed_comparison() -> Comparison {
    Comparison {
        compare: Some(vec![
            "k".to_owned(),
            "harts".to_owned(),
            "names".to_owned(),
            "banks".to_owned(),
        ]),
        ..Comparison::default()
    }
}

/// A `Map` collection is a map from key to instance: two ends' instances with one key are one
/// instance, compared cell by cell, so one changed `pc` is one difference at `[2]`, and the nearest
/// end is the one with the fewest differing leaves counted so. An instance at a key one side
/// lacks is shown whole.
#[test]
fn map_collection_instances_are_paired_by_key() {
    with_compiled(keyed_compiled, |semantics| {
        let compare = keyed_comparison();
        let left = keyed_end(semantics, json!({"harts": harts(20)}));
        let right = keyed_end(semantics, json!({"harts": harts(24)}));
        let difference = differs(
            semantics
                .compare_ends(&compare, side("left", &left), side("right", &right))
                .unwrap(),
        );
        assert_eq!(difference.cell.as_deref(), Some("harts.hart[2].pc"));
        assert_eq!(difference.path.as_deref(), Some("harts.hart[2].pc"));
        assert!(difference.segments.is_empty(), "{difference:?}");
        assert!(difference.also_differ.is_empty(), "{difference:?}");
        assert_eq!(
            (shown(&difference.left), shown(&difference.right)),
            (json!(20), json!(24))
        );
        // Every pair that differs is listed, in the order of the keys.
        let shifted = keyed_end(
            semantics,
            json!({"harts": {"hart": [
                {"id": 1, "pc": 11, "ra": 0},
                {"id": 2, "pc": 20, "ra": 0},
                {"id": 3, "pc": 30, "ra": 5},
            ]}}),
        );
        let difference = differs(
            semantics
                .compare_ends(&compare, side("left", &left), side("right", &shifted))
                .unwrap(),
        );
        assert_eq!(difference.path.as_deref(), Some("harts.hart[1].pc"));
        assert_eq!(difference.also_differ, ["harts.hart[3].ra"]);

        // The nearest end counts one leaf for the changed `pc`, fewer than the three of an end
        // that lacks a hart, which a comparison of the instances as a set would have chosen
        // (it counts the six leaves of two whole instances for the changed `pc`).
        let without_three = keyed_end(
            semantics,
            json!({"harts": {"hart": [
                {"id": 1, "pc": 10, "ra": 0},
                {"id": 2, "pc": 24, "ra": 0},
            ]}}),
        );
        let mut both = left.clone();
        both.ends.extend(without_three.ends.clone());
        let difference = differs(
            semantics
                .compare_ends(&compare, side("left", &both), side("right", &right))
                .unwrap(),
        );
        assert_eq!(difference.outside, "right");
        assert_eq!(difference.path.as_deref(), Some("harts.hart[2].pc"));
        assert_eq!(shown(&difference.left), json!(20));

        // An instance at a key the other side lacks is shown whole, and the other side holds
        // nothing there.
        let difference = differs(
            semantics
                .compare_ends(
                    &compare,
                    side("left", &without_three),
                    side("right", &right),
                )
                .unwrap(),
        );
        assert_eq!(difference.path.as_deref(), Some("harts.hart[3]"));
        assert_eq!(difference.left.value, None);
        assert_eq!(
            shown(&difference.right),
            json!({"id": 3, "pc": 30, "ra": 0})
        );
    });
}

/// A `Map` collection's key is written as a value map's key is (a `String`, a constructor); a
/// missing compared cell is named by its instance's key; two instances with one key are no end of
/// the definition.
#[test]
fn map_collection_keys_are_written_as_map_keys_and_held_once() {
    with_compiled(keyed_compiled, |semantics| {
        let compare = keyed_comparison();
        let left = keyed_end(semantics, json!({"harts": harts(20)}));
        let entry = |n: i64| {
            keyed_end(
                semantics,
                json!({"names": {"entry": [{"name": "boot", "n": n}, {"name": "idle", "n": 0}]}}),
            )
        };
        let difference = differs(
            semantics
                .compare_ends(&compare, side("left", &entry(1)), side("right", &entry(2)))
                .unwrap(),
        );
        assert_eq!(difference.path.as_deref(), Some(r#"names.entry["boot"].n"#));
        let bank = |value: i64| {
            keyed_end(
                semantics,
                json!({"banks": {"bank": [{"reg": "A", "value": 0}, {"reg": "B", "value": value}]}}),
            )
        };
        let difference = differs(
            semantics
                .compare_ends(&compare, side("left", &bank(1)), side("right", &bank(2)))
                .unwrap(),
        );
        assert_eq!(difference.path.as_deref(), Some(r#"banks.bank["B"].value"#));
        assert_eq!(
            serde_json::to_value(&difference).unwrap()["format"],
            "krs-difference/3"
        );

        // A compared cell an instance does not state is named by the instance's key.
        let unstated = keyed_end(semantics, json!({"harts": {"hart": [{"id": 2, "pc": 20}]}}));
        assert_eq!(
            semantics.check_expectation(
                &compare,
                side("expected", &unstated),
                side("actual", &left)
            ),
            Err(EndError::MissingCell {
                side: "expected".to_owned(),
                path: "harts.hart[2].ra".to_owned(),
                what: "Int".to_owned(),
            })
        );
        // Two instances with one key are no end of the definition.
        let twice = json!({"halt": "stuck", "cells": {
            "harts": {"hart": [{"id": 2, "pc": 1, "ra": 0}, {"id": 2, "pc": 2, "ra": 0}]},
        }});
        match semantics.read_end(&twice) {
            Err(EndError::Document { position, message }) => {
                assert_eq!(position, "cells.harts.hart[1]");
                assert!(
                    message.contains("the key 2 of the instance at [0]"),
                    "{message}"
                );
            }
            other => panic!("expected a refusal of the second instance, got {other:?}"),
        }
    });
}

/// A comparison that compares cells of a `Map` collection's instances compares the whole of
/// their key, the instance's identity: a narrowing that leaves the key out is refused, naming
/// it, as is a comparison of a collection whose key is unobservable (the default comparison
/// included), and a view of a key; a narrowing that names the key compares by it.
#[test]
fn a_comparison_of_a_map_collections_cells_compares_its_key() {
    with_compiled(keyed_compiled, |semantics| {
        let left = keyed_end(semantics, json!({"harts": harts(20)}));
        let right = keyed_end(semantics, json!({"harts": harts(24)}));
        let narrowed = |paths: &[&str]| Comparison {
            compare: Some(paths.iter().map(|path| (*path).to_owned()).collect()),
            ..Comparison::default()
        };
        let refused = semantics
            .compare_ends(
                &narrowed(&["harts.hart.pc"]),
                side("left", &left),
                side("right", &right),
            )
            .unwrap_err();
        assert_eq!(
            refused,
            EndError::UncomparedKey {
                collection: "harts.hart".to_owned(),
                key: "harts.hart.id".to_owned(),
                unobservable: false,
            }
        );
        assert!(
            refused
                .to_string()
                .ends_with("; compare `harts.hart.id` too"),
            "{refused}"
        );
        assert_eq!(
            semantics.check_comparison(&narrowed(&["harts.hart.pc"])),
            Err(refused)
        );
        let difference = differs(
            semantics
                .compare_ends(
                    &narrowed(&["harts.hart.id", "harts.hart.pc"]),
                    side("left", &left),
                    side("right", &right),
                )
                .unwrap(),
        );
        assert_eq!(difference.path.as_deref(), Some("harts.hart[2].pc"));
        assert_eq!(difference.compared, ["harts.hart.id", "harts.hart.pc"]);

        // The default comparison compares `ghosts.ghost.v`, whose key no comparison compares.
        let ghosts = semantics
            .check_comparison(&Comparison::default())
            .unwrap_err();
        assert_eq!(
            ghosts,
            EndError::UncomparedKey {
                collection: "ghosts.ghost".to_owned(),
                key: "ghosts.ghost.gid".to_owned(),
                unobservable: true,
            }
        );
        assert!(
            ghosts
                .to_string()
                .contains("the key is, or holds, an unobservable cell"),
            "{ghosts}"
        );
    });
    // A view of a key could give two instances one key.
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let both = [("expected", &ends), ("actual", &ends)];
        let comparison = viewed(semantics, &[("procs.process.pid", "Doubled")], &both).unwrap();
        let refused = semantics
            .check_expectation(&comparison, side("expected", &ends), side("actual", &ends))
            .unwrap_err();
        assert!(
            matches!(&refused, EndError::View { cell, .. } if cell == "procs.process.pid"),
            "{refused:?}"
        );
        assert!(
            refused
                .to_string()
                .contains("the key of the Map collection `procs.process`"),
            "{refused}"
        );
    });
}

#[test]
fn a_value_with_no_document_is_shown_as_k_text_naming_the_part_inside_it() {
    with_semantics(|semantics| {
        let reference = reference(semantics);
        let all = Comparison::default();
        // An instance whose `count` holds an unevaluated application, which has no document.
        let application = only_zero_of_one(semantics);
        let report = reported(semantics, |mut configuration| {
            assert!(replace_cell(
                &mut configuration,
                "Lbl'-LT-'count'-GT-'",
                &application
            ));
            configuration
        });
        let opaque = semantics.end_of(&report).unwrap();
        let error = semantics.end_document(&opaque.ends[0]).unwrap_err();
        assert!(
            matches!(&error, EndError::Document { position, .. } if position == "cells.threads.thread[0].count"),
            "{error:?}"
        );
        // The instance the actual side holds alone is shown whole as K text; `opaque` names the
        // part with no document inside it.
        let none = edited(semantics, &reference, |document| {
            document["cells"]["threads"]["thread"] = json!([]);
        });
        let difference = differs(expectation(semantics, &all, &none, &opaque));
        assert_eq!(difference.path.as_deref(), Some("threads.thread[0]"));
        assert_eq!(difference.left.value, None);
        let rendered = difference.right.value.clone().unwrap();
        assert_eq!(
            (
                rendered.rendering,
                rendered.document.as_ref(),
                rendered.opaque.as_deref()
            ),
            ("k", None, Some(".count")),
            "{rendered:?}"
        );
        let text = rendered.text.unwrap();
        assert!(
            text.contains("<count>") && text.contains("nlyZero"),
            "{text}"
        );
        // Within one instance, the value itself is the part.
        let difference = differs(expectation(semantics, &all, &reference, &opaque));
        assert_eq!(difference.path.as_deref(), Some("threads.thread[0].count"));
        assert_eq!(shown(&difference.left), json!(0));
        let rendered = difference.right.value.unwrap();
        assert_eq!(
            (
                rendered.rendering,
                rendered.document.as_ref(),
                rendered.opaque.as_deref()
            ),
            ("k", None, Some("")),
            "{rendered:?}"
        );
        assert!(rendered.text.unwrap().contains("nlyZero"));
        // The difference document carries the rendering.
        let value =
            serde_json::to_value(differs(expectation(semantics, &all, &none, &opaque))).unwrap();
        assert_eq!(value["right"]["value"]["rendering"], json!("k"));
        assert_eq!(value["right"]["value"]["opaque"], json!(".count"));
        assert!(value["right"]["value"].get("document").is_none());
    });
}

/// Run `test` on the fixture's semantics and its observer's, on one thread with the stack every
/// `krs-exec` operation needs.
fn with_observer(test: impl FnOnce(&mut Semantics, &mut Semantics) + Send) {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(scope, || {
                let load = |(definition, stage): &(DefinitionIr, CompiledStage)| {
                    Semantics::from_stage(definition, stage.clone(), None, &mut Timings::disabled())
                        .unwrap()
                };
                let mut subject = load(compiled());
                let mut observer = load(observer_compiled());
                test(&mut subject, &mut observer);
            })
            .unwrap()
            .join()
            .unwrap();
    });
}

/// The comparison of every observable cell under the views `named` (function by cell), resolved
/// and evaluated in the fixture's own definition at the ends of `sides`.
fn viewed(
    semantics: &mut Semantics,
    named: &[(&str, &str)],
    sides: &[(&str, &Ends)],
) -> Result<Comparison, EndError> {
    let named: BTreeMap<String, String> = named
        .iter()
        .map(|(cell, function)| ((*cell).to_owned(), (*function).to_owned()))
        .collect();
    let mut views = semantics.cell_views(semantics, &named)?;
    let sides = sides
        .iter()
        .map(|(name, ends)| side(name, ends))
        .collect::<Vec<_>>();
    views.evaluate(semantics, None, &sides)?;
    Ok(Comparison {
        views,
        ..Comparison::default()
    })
}

/// The reference end with its `bus` replaced by `bus` (event documents).
fn with_bus(semantics: &Semantics, ends: &Ends, bus: Json) -> Ends {
    edited(semantics, ends, |document| document["cells"]["bus"] = bus)
}

/// A view's refusal message, the error's display.
fn refusal(result: Result<Comparison, EndError>) -> String {
    match result {
        Err(error @ EndError::View { .. }) => error.to_string(),
        other => panic!("expected a view's refusal, got {other:?}"),
    }
}

#[test]
fn evaluate_computes_a_function_of_the_definition_at_values() {
    with_semantics(|semantics| {
        let read = |addr: i64| ctor(semantics, "CpuEvent::Read", vec![("addr", addr.into())]);
        let log = Value::list([read(1), read(2)]);
        assert_eq!(
            semantics
                .evaluate("EventCount", vec![("log", log)])
                .unwrap(),
            2.into()
        );
        assert_eq!(
            semantics
                .evaluate("Sum", vec![("m", 3.into()), ("n", 4.into())])
                .unwrap(),
            7.into()
        );
        // Outside a partial function's domain, and at a value the definition leaves to the
        // implementation, there is no value.
        let none = semantics
            .evaluate("OnlyZero", vec![("n", 5.into())])
            .unwrap_err();
        assert!(
            matches!(none, krs_exec::EvaluationError::NoValue(_)),
            "{none}"
        );
        let a = ctor(semantics, "Register::A", Vec::new());
        let b = ctor(semantics, "Register::B", Vec::new());
        let chosen = semantics
            .evaluate(
                "RegisterOrder",
                vec![("regs", Value::map([(a, 1.into()), (b, 2.into())]))],
            )
            .unwrap_err();
        assert!(
            matches!(chosen, krs_exec::EvaluationError::NoValue(_)),
            "{chosen}"
        );
        // A constructor is no function.
        let wrong = semantics
            .evaluate("CpuEvent::Read", vec![("addr", 1.into())])
            .unwrap_err();
        assert!(
            matches!(wrong, krs_exec::EvaluationError::Application(_)),
            "{wrong}"
        );
    });
}

#[test]
fn a_viewed_cell_is_compared_on_its_view_and_shown_as_the_viewed_value() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let write = |addr: i64| json!({"Write": {"addr": addr, "value": 0}});
        // The same number of events, other events: equal under the view, not without it.
        let same_count = with_bus(semantics, &ends, json!([write(1), write(2), write(3)]));
        let comparison = viewed(
            semantics,
            &[("bus", "EventCount")],
            &[("expected", &same_count), ("actual", &ends)],
        )
        .unwrap();
        assert_eq!(
            expectation(semantics, &comparison, &same_count, &ends),
            Compared::Equal
        );
        let raw = differs(expectation(
            semantics,
            &Comparison::default(),
            &same_count,
            &ends,
        ));
        assert_eq!(raw.path.as_deref(), Some("bus[0]"));
        // Fewer events: the difference is at the viewed cell, between the viewed values.
        let fewer = with_bus(semantics, &ends, json!([write(1), write(2)]));
        let comparison = viewed(
            semantics,
            &[("bus", "EventCount")],
            &[("left", &fewer), ("right", &ends)],
        )
        .unwrap();
        let difference = differs(
            semantics
                .compare_ends(&comparison, side("left", &fewer), side("right", &ends))
                .unwrap(),
        );
        assert_eq!(difference.at, DifferenceAt::Cell);
        assert_eq!(difference.path.as_deref(), Some("bus"));
        assert!(difference.segments.is_empty());
        assert_eq!(shown(&difference.left), json!(2));
        assert_eq!(shown(&difference.right), json!(3));
        assert_eq!(
            serde_json::to_value(&difference).unwrap()["views"],
            json!({"bus": "EventCount"})
        );
    });
}

#[test]
fn a_view_without_a_value_at_an_end_refuses_the_comparison() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        // `pc` is 256, outside `OnlyZero`'s domain.
        let partial = refusal(viewed(
            semantics,
            &[("pc", "OnlyZero")],
            &[("expected", &ends), ("actual", &ends)],
        ));
        assert!(
            partial.starts_with(
                "the view `OnlyZero` of the cell `pc`: it has no value at the expected end's `pc`: the definition gives it no value"
            ),
            "{partial}"
        );
        // `regs` has two keys, whose `keys_list` order the definition leaves to the
        // implementation: a view never rests on k-rust's choice.
        let chosen = refusal(viewed(
            semantics,
            &[("regs", "RegisterOrder")],
            &[("expected", &ends), ("actual", &ends)],
        ));
        assert!(
            chosen.starts_with(
                "the view `RegisterOrder` of the cell `regs`: it has no value at the expected end's `regs`: the definition gives it no value: its result holds an unevaluated application of the builtin function `MAP.keys_list`"
            ),
            "{chosen}"
        );
        // With a value at `pc` = 0 the same view applies.
        let zero = edited(semantics, &ends, |document| {
            document["cells"]["pc"] = json!(0);
        });
        let comparison = viewed(
            semantics,
            &[("pc", "OnlyZero")],
            &[("expected", &zero), ("actual", &zero)],
        )
        .unwrap();
        assert_eq!(
            expectation(semantics, &comparison, &zero, &zero),
            Compared::Equal
        );
    });
}

#[test]
fn a_view_must_be_a_one_parameter_function_admitting_an_observable_compared_leaf_cell() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let both = [("expected", &ends), ("actual", &ends)];
        let sort = refusal(viewed(semantics, &[("bus", "Doubled")], &both));
        assert!(
            sort.contains("is of sort Int, which does not admit the cell's sort List"),
            "{sort}"
        );
        let arity = refusal(viewed(semantics, &[("pc", "Sum")], &both));
        assert!(
            arity.contains("takes 2 parameters; a view takes exactly one"),
            "{arity}"
        );
        let group = refusal(viewed(semantics, &[("cpu", "EventCount")], &both));
        assert!(group.contains("the cell is a group cell"), "{group}");
        let constructor = refusal(viewed(semantics, &[("pc", "CpuEvent::Read")], &both));
        assert!(
            constructor.contains("CpuEvent::Read` is a constructor"),
            "{constructor}"
        );
        assert!(matches!(
            viewed(semantics, &[("z", "Doubled")], &both),
            Err(EndError::Unobservable { .. })
        ));
        // A view of a cell the comparison does not compare would change nothing it decides.
        let mut narrowed = viewed(semantics, &[("bus", "EventCount")], &both).unwrap();
        narrowed.compare = Some(vec!["pc".to_owned()]);
        let outside = semantics
            .check_expectation(&narrowed, side("expected", &ends), side("actual", &ends))
            .unwrap_err();
        assert!(
            outside
                .to_string()
                .contains("the comparison does not compare the cell"),
            "{outside}"
        );
    });
}

#[test]
fn a_view_declared_by_an_observer_package_is_evaluated_there_and_shown_at_its_sort() {
    with_observer(|subject, observer| {
        // The compared definition does not hold the observer's view.
        assert!(subject.values().function_decl("LogShape").is_err());
        let ends = reference(subject);
        let fewer = with_bus(
            subject,
            &ends,
            json!([{"Read": {"addr": 1}}, {"Read": {"addr": 2}}]),
        );
        // The observer's view of its own sort, and one built from the compared definition's
        // constructors: both carried across by declaration.
        let read = ctor(subject, "CpuEvent::Read", vec![("addr", 0.into())]);
        let mut log = match ends.ends[0].value("bus") {
            Some(Value::List(items)) => items.clone(),
            other => panic!("a list bus: {other:?}"),
        };
        log.push(read);
        assert_eq!(
            observer
                .evaluate(
                    "WithRead",
                    vec![("log", ends.ends[0].value("bus").unwrap().clone())]
                )
                .unwrap(),
            Value::List(log)
        );
        let named = BTreeMap::from([("bus".to_owned(), "LogShape".to_owned())]);
        let mut views = subject.cell_views(observer, &named).unwrap();
        views
            .evaluate(
                observer,
                Some(subject),
                &[side("left", &fewer), side("right", &ends)],
            )
            .unwrap();
        let comparison = Comparison {
            views,
            ..Comparison::default()
        };
        let difference = differs(
            subject
                .compare_ends(&comparison, side("left", &fewer), side("right", &ends))
                .unwrap(),
        );
        // The viewed value is of the observer's sort `Summary`, written by the observer.
        assert_eq!(difference.path.as_deref(), Some("bus.Counted.events"));
        assert_eq!(shown(&difference.left), json!(2));
        assert_eq!(shown(&difference.right), json!(3));
        assert_eq!(
            subject
                .compare_ends(&comparison, side("left", &ends), side("right", &ends))
                .unwrap(),
            Compared::Equal
        );
        // Views resolved in the observer are evaluated there only.
        let mut views = subject.cell_views(observer, &named).unwrap();
        assert!(matches!(
            views.evaluate(subject, None, &[side("left", &ends)]),
            Err(EndError::State(_))
        ));
        // At the ends of the definition they were resolved for, which names a value's place.
        assert!(matches!(
            views.evaluate(observer, None, &[side("left", &ends)]),
            Err(EndError::State(_))
        ));
    });
}

/// The views `ClimbAbove` of `cell`, resolved and evaluated in `observer` at the ends of `sides`
/// within a budget of polls.
fn climb_above(
    subject: &Semantics,
    observer: &mut Semantics,
    cell: &str,
    sides: &[Side<'_>],
) -> Result<(), EndError> {
    let named = BTreeMap::from([(cell.to_owned(), "ClimbAbove".to_owned())]);
    let mut views = subject.cell_views(observer, &named)?;
    views.evaluate_within(observer, Some(subject), sides, Some(10_000))
}

/// A view with no value at one value refuses the comparison even where its evaluation at another
/// value stops, whichever is evaluated first: the order of the sides, or of a repeated cell's
/// instances, chooses the value the refusal names, never whether the comparison is refused.
#[test]
fn a_view_with_no_value_refuses_whichever_value_stops_first() {
    with_observer(|subject, observer| {
        let ends = reference(subject);
        let refusal = |result: Result<(), EndError>| match result {
            Err(error @ EndError::View { .. }) => error.to_string(),
            other => panic!("expected a view's refusal, got {other:?}"),
        };
        let at = |pc: i64| with_cells(subject, &ends, |cells| cells["pc"] = json!(pc));
        let (up, zero) = (at(1), at(0));
        for (sides, refused) in [
            ([side("left", &up), side("right", &zero)], "right"),
            ([side("left", &zero), side("right", &up)], "left"),
        ] {
            let message = refusal(climb_above(subject, observer, "pc", &sides));
            assert!(
                message.starts_with(&format!(
                    "the view `ClimbAbove` of the cell `pc`: it has no value at the {refused} end's `pc`: the definition gives it no value"
                )),
                "{message}"
            );
        }
        // With no value refused, the stop is reported.
        assert!(matches!(
            climb_above(
                subject,
                observer,
                "pc",
                &[side("left", &up), side("right", &up)]
            ),
            Err(EndError::ViewStopped { .. })
        ));

        // The instances of a repeated cell, in either order.
        let threads = |counts: [i64; 2]| {
            with_cells(subject, &ends, |cells| {
                cells["threads"]["thread"] = json!([
                    {"id": 1, "count": counts[0]},
                    {"id": 2, "count": counts[1]},
                ]);
            })
        };
        for (counts, refused) in [([1, 0], 1), ([0, 1], 0)] {
            let ends = threads(counts);
            let message = refusal(climb_above(
                subject,
                observer,
                "threads.thread.count",
                &[side("left", &ends)],
            ));
            assert!(
                message.contains(&format!(
                    "it has no value at the left end's `threads.thread[{refused}].count`: the definition gives it no value"
                )),
                "{message}"
            );
        }

        // A value with a part that has no KRS description refuses without an evaluation, so a
        // stop at the other side, in either order, does not hide it.
        let climbing = threads([1, 1]);
        let application = only_zero_of_one(subject);
        let report = reported(subject, |mut configuration| {
            assert!(replace_cell(
                &mut configuration,
                "Lbl'-LT-'count'-GT-'",
                &application
            ));
            configuration
        });
        let opaque = subject.end_of(&report).unwrap();
        for (sides, refused) in [
            ([side("left", &climbing), side("right", &opaque)], "right"),
            ([side("left", &opaque), side("right", &climbing)], "left"),
        ] {
            let message = refusal(climb_above(
                subject,
                observer,
                "threads.thread.count",
                &sides,
            ));
            assert!(
                message.contains(&format!(
                    "it has no value at the {refused} end's `threads.thread[0].count`: the cell holds an unevaluated application of the function "
                )),
                "{message}"
            );
        }
    });
}

/// A view's refusal and its stop name an instance of a `Map` collection by its key and one of a
/// `Set` collection by its canonical text, as a difference names them, not by where the end holds
/// them.
#[test]
fn a_view_names_a_collection_instance_as_a_difference_does() {
    with_observer(|subject, observer| {
        let ends = reference(subject);
        let refusal = |result: Result<(), EndError>| match result {
            Err(error @ EndError::View { .. }) => error.to_string(),
            other => panic!("expected a view's refusal, got {other:?}"),
        };
        for (pids, refused) in [([7, 3], 3), ([3, 7], 7)] {
            let procs = with_cells(subject, &ends, |cells| {
                cells["procs"]["process"] = json!([
                    {"pid": pids[0], "ticks": 1},
                    {"pid": pids[1], "ticks": 0},
                ]);
            });
            let message = refusal(climb_above(
                subject,
                observer,
                "procs.process.ticks",
                &[side("left", &procs)],
            ));
            assert!(
                message.contains(&format!(
                    "it has no value at the left end's `procs.process[{refused}].ticks`: the definition gives it no value"
                )),
                "{message}"
            );
        }
        let objects = with_cells(subject, &ends, |cells| {
            cells["objects"]["obj"] = json!([{"oid": 4}, {"oid": 0}]);
        });
        let message = refusal(climb_above(
            subject,
            observer,
            "objects.obj.oid",
            &[side("left", &objects)],
        ));
        assert!(
            message.contains(
                r#"it has no value at the left end's `objects.obj{{"oid":0}}.oid`: the definition gives it no value"#
            ),
            "{message}"
        );
        // A stop is named so too.
        let procs = with_cells(subject, &ends, |cells| {
            cells["procs"]["process"] = json!([{"pid": 7, "ticks": 1}]);
        });
        match climb_above(
            subject,
            observer,
            "procs.process.ticks",
            &[side("left", &procs)],
        ) {
            Err(error @ EndError::ViewStopped { .. }) => assert!(
                error
                    .to_string()
                    .contains("at the left end's `procs.process[7].ticks`, "),
                "{error}"
            ),
            other => panic!("expected a view's stop, got {other:?}"),
        }
    });
}

/// The comparison of every observable cell under the view `Positive` of `cell`, evaluated at
/// the ends of `sides`.
fn positive(semantics: &mut Semantics, cell: &str, sides: &[&Ends]) -> Comparison {
    let named = ["a", "b", "c", "d"];
    let sides = sides
        .iter()
        .zip(named)
        .map(|(ends, name)| (name, *ends))
        .collect::<Vec<_>>();
    viewed(semantics, &[(cell, "Positive")], &sides).unwrap()
}

/// `left` against `right` under `comparison`.
fn compared(semantics: &Semantics, comparison: &Comparison, left: &Ends, right: &Ends) -> Compared {
    semantics
        .compare_ends(comparison, side("left", left), side("right", right))
        .unwrap()
}

/// The reference end with `edit` applied to its cells' document.
fn with_cells(semantics: &Semantics, ends: &Ends, edit: impl FnOnce(&mut Json)) -> Ends {
    edited(semantics, ends, |document| edit(&mut document["cells"]))
}

#[test]
fn a_view_applies_in_every_instance_and_a_difference_always_names_the_views() {
    with_semantics(|semantics| {
        let ends = reference(semantics);
        let views =
            |cell: &str, function: &str| BTreeMap::from([(cell.to_owned(), function.to_owned())]);

        // A `List` collection: each instance viewed at its index.
        let threads = |semantics: &Semantics, counts: [i64; 2]| {
            with_cells(semantics, &ends, |cells| {
                cells["threads"]["thread"] = json!([
                    {"id": 1, "count": counts[0]},
                    {"id": 2, "count": counts[1]},
                ]);
            })
        };
        let (a, b, c) = (
            threads(semantics, [5, -3]),
            threads(semantics, [7, -1]),
            threads(semantics, [5, 4]),
        );
        let comparison = positive(semantics, "threads.thread.count", &[&a, &b, &c]);
        assert_eq!(compared(semantics, &comparison, &a, &b), Compared::Equal);
        let difference = differs(compared(semantics, &comparison, &a, &c));
        assert_eq!(difference.path.as_deref(), Some("threads.thread[1].count"));
        assert_eq!(
            (shown(&difference.left), shown(&difference.right)),
            (json!(0), json!(1))
        );
        assert_eq!(difference.views, views("threads.thread.count", "Positive"));

        // A set collection: its viewed instances are a set, so two objects that view alike are
        // one viewed instance, and an instance is named by its viewed content.
        let objects = |semantics: &Semantics, oids: &[i64]| {
            with_cells(semantics, &ends, |cells| {
                cells["objects"]["obj"] = oids.iter().map(|oid| json!({"oid": oid})).collect();
            })
        };
        let (two, one, mixed) = (
            objects(semantics, &[1, 2]),
            objects(semantics, &[3]),
            objects(semantics, &[-1, 2]),
        );
        let comparison = positive(semantics, "objects.obj.oid", &[&two, &one, &mixed]);
        assert_eq!(
            compared(semantics, &comparison, &two, &one),
            Compared::Equal
        );
        let difference = differs(compared(semantics, &comparison, &mixed, &one));
        assert_eq!(
            difference.path.as_deref(),
            Some(r#"objects.obj{{"oid":0}}"#)
        );
        assert_eq!(shown(&difference.left), json!({"oid": 0}));
        assert_eq!(difference.right.value, None);
        assert_eq!(difference.views, views("objects.obj.oid", "Positive"));

        // An optional leaf cell: a present value is viewed, an absent one stays absent.
        let timer = |semantics: &Semantics, value: Json| {
            with_cells(semantics, &ends, |cells| cells["timer"] = value)
        };
        let (five, six, absent) = (
            timer(semantics, json!([5])),
            timer(semantics, json!([6])),
            timer(semantics, json!([])),
        );
        let comparison = positive(semantics, "timer", &[&five, &six, &absent]);
        assert_eq!(
            compared(semantics, &comparison, &five, &six),
            Compared::Equal
        );
        let difference = differs(compared(semantics, &comparison, &five, &absent));
        assert_eq!(difference.path.as_deref(), Some("timer"));
        assert_eq!(
            (shown(&difference.left), shown(&difference.right)),
            (json!([1]), json!([]))
        );

        // A leaf cell of an optional group.
        let mark = |semantics: &Semantics, seen: i64| {
            with_cells(semantics, &ends, |cells| {
                cells["mark"] = json!([{"seen": seen}]);
            })
        };
        let (three, four) = (mark(semantics, 3), mark(semantics, 4));
        let comparison = positive(semantics, "mark.seen", &[&three, &four]);
        assert_eq!(
            compared(semantics, &comparison, &three, &four),
            Compared::Equal
        );

        // A difference at a cell no view applies to, and one in the class, name the views too:
        // the comparison that found them is weaker than the one without views.
        let other_pc = with_cells(semantics, &ends, |cells| cells["pc"] = json!(1));
        let stopped = edited(semantics, &ends, |document| {
            document["halt"] = json!("stopped");
            document["rule"] = json!("crate::finish");
        });
        let comparison = viewed(
            semantics,
            &[("bus", "EventCount")],
            &[("a", &ends), ("b", &other_pc), ("c", &stopped)],
        )
        .unwrap();
        let difference = differs(compared(semantics, &comparison, &ends, &other_pc));
        assert_eq!(difference.path.as_deref(), Some("pc"));
        assert_eq!(difference.views, views("bus", "EventCount"));
        let difference = differs(compared(semantics, &comparison, &ends, &stopped));
        assert_eq!(difference.at, DifferenceAt::Class);
        assert_eq!(difference.views, views("bus", "EventCount"));
    });
}

/// The inputs of a case on the fixture that bind the reference state's variables, `pgm` the
/// program.
fn reference_inputs(pgm: &Json) -> Json {
    json!({
        "pgm": pgm,
        "regs": {"A": 1, "B": 2},
        "f": {"Flags": {"zf": false, "cf": true}},
        "pc": 256,
        "bus": [{"Read": {"addr": 1}}, {"Read": {"addr": 2}}, {"Read": {"addr": 3}}],
        "memory": {"5": 7, "6": 8},
        "ime": false,
        "w": 9,
        "z": 10,
    })
}

/// `value` as a TOML inline value: a table's keys quoted, a string as JSON quotes it (which TOML
/// reads alike for the strings these documents hold).
fn toml_inline(value: &Json) -> String {
    match value {
        Json::Object(table) => {
            let members = table
                .iter()
                .map(|(key, value)| {
                    format!("{} = {}", Json::from(key.as_str()), toml_inline(value))
                })
                .collect::<Vec<_>>();
            format!("{{ {} }}", members.join(", "))
        }
        Json::Array(items) => {
            let items = items.iter().map(toml_inline).collect::<Vec<_>>();
            format!("[{}]", items.join(", "))
        }
        Json::Null => panic!("TOML has no null"),
        scalar => scalar.to_string(),
    }
}

/// `table` as a TOML document, each top-level key on its own line with an inline value.
fn toml_table(table: &Json) -> String {
    table
        .as_object()
        .unwrap()
        .iter()
        .fold(String::new(), |mut document, (key, value)| {
            let _ = writeln!(
                document,
                "{} = {}",
                Json::from(key.as_str()),
                toml_inline(value)
            );
            document
        })
}

/// The fixture, its observer, [`OPEN`] and [`CONSOLE`] as a workspace, with the documents `krs compare` reads
/// in the fixture's package: `end.toml`, the end of `finish(3)` from the reference state;
/// `moved.json`, that end with `pc` and `bus` changed; `read.json`, that end with the address of
/// `bus`'s first event changed; `partial.json`, that end without `pc`; `cases.toml`, the named
/// cases `finish` and `toss` from the reference state; and `expect.json`, a case that expects
/// `finish(3)`'s end on `k` and `pc`.
struct CompareWorkspace {
    directory: krs_test_support::TempDir,
    target: krs_test_support::SharedFixtureTarget,
    /// The end document of `finish(3)`'s end, as the definition writes it.
    end: Json,
}

impl CompareWorkspace {
    fn new() -> Self {
        // The end of `finish(3)` from the reference state, written by the definition itself.
        let mut end = Json::Null;
        with_semantics(|semantics| {
            let pgm = ctor(semantics, "Cmd::Finish", vec![("value", 3.into())]);
            let ends = run_end(semantics, pgm, None);
            end = semantics.end_document(&ends.ends[0]).unwrap();
        });
        assert_eq!(end["halt"], "stuck", "{end}");
        let directory = temp_dir();
        let root = directory.path();
        write_package(
            root,
            "language",
            FIXTURE,
            &manifest(PACKAGE, "ORG-KRS-EXEC-ENDS", "", false),
        );
        write_package(
            root,
            "observe",
            OBSERVER,
            &manifest(
                OBSERVER_PACKAGE,
                "ORG-KRS-EXEC-ENDS-OBSERVE",
                &format!("ends = {{ package = \"{PACKAGE}\", path = \"../language\" }}\n"),
                false,
            ),
        );
        write_package(
            root,
            "open",
            OPEN,
            &manifest(OPEN_PACKAGE, "ORG-KRS-EXEC-ENDS-OPEN", "", false),
        );
        write_package(
            root,
            "console",
            CONSOLE,
            &manifest(CONSOLE_PACKAGE, "ORG-KRS-EXEC-ENDS-CONSOLE", "", false),
        );
        fs::write(
            root.join("Cargo.toml"),
            "[workspace]\nmembers = [\"language\", \"observe\", \"open\", \"console\"]\nresolver = \"3\"\n",
        )
        .unwrap();
        let language = root.join("language");
        let write =
            |file: &str, contents: String| fs::write(language.join(file), contents).unwrap();
        write("end.toml", toml_table(&end));
        let mut moved = end.clone();
        moved["cells"]["pc"] = json!(257);
        moved["cells"]["bus"] = json!([{"Write": {"addr": 9, "value": 9}}, {"Read": {"addr": 2}}]);
        write("moved.json", moved.to_string());
        let mut read = end.clone();
        read["cells"]["bus"][0] = json!({"Read": {"addr": 9}});
        write("read.json", read.to_string());
        let mut partial = end.clone();
        partial["cells"].as_object_mut().unwrap().remove("pc");
        write("partial.json", partial.to_string());
        let finish = json!({"Finish": {"value": 3}});
        let toss = json!({"Toss": {"value": 0}});
        write(
            "cases.toml",
            format!(
                "[[case]]\n{}\n[[case]]\n{}",
                toml_table(&json!({"name": "finish", "inputs": reference_inputs(&finish)})),
                toml_table(&json!({"name": "toss", "inputs": reference_inputs(&toss)})),
            ),
        );
        write(
            "expect.json",
            json!({
                "inputs": reference_inputs(&finish),
                "expect": {
                    "halt": "stuck",
                    "compare": ["k", "pc"],
                    "cells": {"k": {"$seq": [{"Done": {"value": 3}}]}, "pc": 256},
                },
            })
            .to_string(),
        );
        Self {
            directory,
            target: shared_fixture_target(),
            end,
        }
    }

    /// `krs compare` on the fixture with `arguments`, from its package: the exit status, stdout
    /// and stderr.
    fn compare(&self, arguments: &[&str]) -> (Option<i32>, String, String) {
        self.krs("language", PACKAGE, "compare", arguments)
    }

    /// `krs VERB --package PACKAGE --definition main ARGUMENTS` from the workspace member
    /// `member`: the exit status, stdout and stderr.
    fn krs(
        &self,
        member: &str,
        package: &str,
        verb: &str,
        arguments: &[&str],
    ) -> (Option<i32>, String, String) {
        let mut process = krs_command!();
        fixture_build_env(&mut process, self.target.path());
        let output = process
            .current_dir(self.directory.path().join(member))
            .arg(verb)
            .args(["--package", package, "--definition", "main"])
            .args(arguments)
            .output()
            .unwrap();
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (
            output.status.code(),
            text(&output.stdout),
            text(&output.stderr),
        )
    }
}

/// `krs compare` reads each side as an end document or a case document, whose case it runs
/// (`FILE#NAME` naming a named case), and prints `equal` or the first difference in the lines
/// `krs run --case` prints, with the cells that also differ, or as a `krs-compare/1` document
/// whose difference is a `krs-difference/3` document; `--compare` narrows the compared cells, and
/// `--view` compares a cell on a view's value, evaluated in the compared definition or in the
/// observer `--observer` names. Two runs that may end elsewhere are inconclusive (exit 3);
/// `--expect` checks a side against a case's expectation; an end document that leaves out a
/// compared cell is refused (exit 2, as a usage error), naming it, before the case runs.
#[test]
fn krs_compare_reads_ends_and_cases_and_prints_the_first_difference() {
    let workspace = CompareWorkspace::new();
    compare_ends_and_runs(&workspace);
    compare_under_views(&workspace);
    compare_against_expectations_and_refusals(&workspace);
}

fn compare_ends_and_runs(workspace: &CompareWorkspace) {
    // A TOML end document and a named case's run: equal.
    let (code, stdout, stderr) = workspace.compare(&["end.toml", "cases.toml#finish"]);
    assert_eq!(
        (code, stdout.as_str()),
        (Some(0), "krs compare: equal\n"),
        "{stderr}"
    );

    // The first difference in declaration order, the others listed after it.
    let (code, stdout, stderr) = workspace.compare(&["moved.json", "cases.toml#finish"]);
    assert_eq!(code, Some(1), "{stderr}");
    assert_eq!(
        stdout,
        "krs compare: differs at `pc`\n  left:  257\n  right: 256\n  also differ: `bus`\n"
    );
    let (code, stdout, stderr) =
        workspace.compare(&["moved.json", "cases.toml#finish", "--output", "json"]);
    assert_eq!(code, Some(1), "{stderr}");
    let document: Json = serde_json::from_str(&stdout).unwrap();
    assert_eq!(document["schema"], "krs-compare/1", "{document}");
    assert_eq!(document["verdict"], "differs", "{document}");
    let difference = &document["difference"];
    assert_eq!(difference["format"], DIFFERENCE_FORMAT, "{difference}");
    assert_eq!(difference["path"], "pc", "{difference}");
    assert_eq!(difference["also_differ"], json!(["bus"]), "{difference}");
    assert_eq!(difference["left"]["name"], "left", "{difference}");
    assert_eq!(difference["left"]["value"]["document"], 257, "{difference}");
    assert_eq!(
        difference["right"]["value"]["document"], 256,
        "{difference}"
    );

    // A constructor's field is named with its constructor, in the human line as in the document.
    let (code, stdout, stderr) = workspace.compare(&["read.json", "end.toml", "--compare", "bus"]);
    assert_eq!(code, Some(1), "{stderr}");
    assert_eq!(
        stdout,
        "krs compare: differs at `bus[0].Read.addr`\n  left:  9\n  right: 1\n"
    );
    let (code, stdout, stderr) = workspace.compare(&[
        "read.json",
        "end.toml",
        "--compare",
        "bus",
        "--output",
        "json",
    ]);
    assert_eq!(code, Some(1), "{stderr}");
    let document: Json = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        document["difference"]["path"], "bus[0].Read.addr",
        "{document}"
    );
    assert_eq!(
        document["difference"]["segments"],
        json!(["[0]", ".Read.addr"]),
        "{document}"
    );

    // Narrowed to cells both sides agree on.
    let (code, stdout, stderr) = workspace.compare(&[
        "moved.json",
        "cases.toml#finish",
        "--compare",
        "k,f",
        "--compare",
        "cpu",
    ]);
    assert_eq!(
        (code, stdout.as_str()),
        (Some(0), "krs compare: equal\n"),
        "{stderr}"
    );

    // A run that chose among successors is not its case's only end.
    let (code, stdout, stderr) = workspace.compare(&["cases.toml#toss", "cases.toml#toss"]);
    assert_eq!(code, Some(3), "{stderr}");
    assert!(
        stdout.starts_with("krs compare: inconclusive: the left side's ends are incomplete: "),
        "{stdout}"
    );
}

fn compare_under_views(workspace: &CompareWorkspace) {
    // A view of the compared definition: the logs differ, their lengths too.
    let (code, stdout, stderr) = workspace.compare(&[
        "moved.json",
        "cases.toml#finish",
        "--compare",
        "bus",
        "--view",
        "bus=EventCount",
    ]);
    assert_eq!(code, Some(1), "{stderr}");
    assert_eq!(
        stdout,
        "krs compare: differs at `bus`\n  left:  2\n  right: 3\n  views: `bus` = `EventCount`\n"
    );
    // A view of the observer, shown at its own sort; and one under which the ends are equal,
    // which the verdict names.
    let observer = format!("{OBSERVER_PACKAGE}:main");
    let (code, stdout, stderr) = workspace.compare(&[
        "moved.json",
        "end.toml",
        "--compare",
        "bus",
        "--view",
        "bus=LogShape",
        "--observer",
        &observer,
        "--output",
        "json",
    ]);
    assert_eq!(code, Some(1), "{stderr}");
    let document: Json = serde_json::from_str(&stdout).unwrap();
    let difference = &document["difference"];
    assert_eq!(difference["path"], "bus.Counted.events", "{difference}");
    assert_eq!(
        difference["views"],
        json!({"bus": "LogShape"}),
        "{difference}"
    );
    assert_eq!(document["observer"], json!(observer), "{document}");
    assert_eq!(difference["left"]["value"]["document"], 2, "{difference}");
    let (code, stdout, stderr) = workspace.compare(&[
        "end.toml",
        "cases.toml#finish",
        "--view",
        "bus=WithRead",
        "--observer",
        &observer,
    ]);
    assert_eq!(code, Some(0), "{stderr}");
    assert_eq!(
        stdout,
        format!("krs compare: equal\n  views: `bus` = `WithRead`, in `{observer}`\n")
    );
}

fn compare_against_expectations_and_refusals(workspace: &CompareWorkspace) {
    // A side checked against a case's expectation, as `krs run --case` checks a run's end.
    let (code, stdout, stderr) = workspace.compare(&["--expect", "expect.json", "moved.json"]);
    assert_eq!(code, Some(1), "{stderr}");
    assert_eq!(
        stdout,
        "krs compare: expectation unmet at `pc`\n  expected: 256\n  actual:   257\n"
    );
    let (code, stdout, stderr) =
        workspace.compare(&["--expect", "expect.json", "cases.toml#finish"]);
    assert_eq!(
        (code, stdout.as_str()),
        (Some(0), "krs compare: expectation met\n"),
        "{stderr}"
    );

    // A compared cell an end document leaves out is refused, naming it, before the case runs;
    // an end document has no named case.
    let (code, stdout, stderr) = workspace.compare(&["partial.json", "cases.toml#toss"]);
    assert_eq!(code, Some(2), "{stdout}");
    assert!(
        stderr.contains("`partial.json`: the left end does not state the compared cell `pc`"),
        "{stderr}"
    );
    let (code, _, stderr) = workspace.compare(&["end.toml#finish", "cases.toml#finish"]);
    assert_eq!(code, Some(2), "{stderr}");
    assert!(
        stderr.contains("`end.toml` is an end document, which states one end and no named case"),
        "{stderr}"
    );
}

/// `krs run --output end` prints the run's end as the end document `krs compare` reads, alone on
/// stdout: the full end of a case's run, which reads back as equal to the case's end; at depth 0,
/// the configured state, an input applied with `$call` evaluated. An end with no document (an
/// unevaluated application in a cell) is refused, exit 2, naming its position; an inconclusive
/// halt has no end, so nothing is printed and the run has no answer (exit 3). A case's own depth
/// stays its question, so `--depth` beside it is a usage error.
#[test]
fn krs_run_output_end_prints_the_end_document_krs_compare_reads() {
    let workspace = CompareWorkspace::new();
    let language = workspace.directory.path().join("language");
    let run = |arguments: &[&str]| workspace.krs("language", PACKAGE, "run", arguments);

    // A case's run: its end document, byte for byte the one the definition writes, which reads
    // back as equal to the case's end.
    let (code, stdout, stderr) = run(&[
        "--case",
        "cases.toml",
        "--case-name",
        "finish",
        "--output",
        "end",
    ]);
    assert_eq!(code, Some(0), "{stderr}");
    assert_eq!(stdout, format!("{}\n", workspace.end));
    assert!(stderr.contains("krs run: stuck after 1 step"), "{stderr}");
    fs::write(language.join("printed.json"), &stdout).unwrap();
    let (code, compared, stderr) = workspace.compare(&["printed.json", "cases.toml#finish"]);
    assert_eq!(
        (code, compared.as_str()),
        (Some(0), "krs compare: equal\n"),
        "{stderr}"
    );

    // Depth 0 from inputs given on the command line: the configured state, the application of
    // `Doubled` evaluated to its value.
    let inputs = reference_inputs(&json!({"Finish": {"value": 3}}));
    let bindings = inputs
        .as_object()
        .unwrap()
        .iter()
        .map(|(name, document)| {
            let document = if name == "pc" {
                json!({"$call": {"Doubled": {"n": 128}}})
            } else {
                document.clone()
            };
            format!("{name}={document}")
        })
        .collect::<Vec<_>>();
    let mut arguments = bindings
        .iter()
        .flat_map(|binding| ["--input", binding.as_str()])
        .collect::<Vec<_>>();
    arguments.extend(["--depth", "0", "--output", "end"]);
    let (code, stdout, stderr) = run(&arguments);
    assert_eq!(code, Some(0), "{stderr}");
    let start: Json = serde_json::from_str(&stdout).unwrap();
    assert_eq!(start["halt"], "depth-bound", "{start}");
    assert_eq!(start["cells"]["pc"], 256, "{start}");
    assert_eq!(
        start["cells"]["k"],
        json!({"$seq": [{"Finish": {"value": 3}}]}),
        "{start}"
    );
    // It reads back as the end of depth 0 from the reference inputs, whose `pc` is that value.
    fs::write(language.join("start.json"), &stdout).unwrap();
    fs::write(
        language.join("start-case.json"),
        json!({"inputs": inputs, "run": {"depth": 0}}).to_string(),
    )
    .unwrap();
    let (code, compared, stderr) = workspace.compare(&["start.json", "start-case.json"]);
    assert_eq!(
        (code, compared.as_str()),
        (Some(0), "krs compare: equal\n"),
        "{stderr}"
    );

    // A case's depth is the case's question.
    let (code, stdout, stderr) = run(&[
        "--case",
        "start-case.json",
        "--depth",
        "1",
        "--output",
        "end",
    ]);
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{stderr}");
    assert!(stderr.contains("both bound the run"), "{stderr}");

    // An unevaluated application in a cell has no document: refused, naming its position.
    let open = |arguments: &[&str]| workspace.krs("open", OPEN_PACKAGE, "run", arguments);
    let opaque = json!({"Quit": {"code": {"$call": {"Opaque": {"a": 2}}}}});
    let (code, stdout, stderr) = open(&["--input", &format!("pgm={opaque}"), "--output", "end"]);
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{stderr}");
    assert!(stderr.contains("krs run: stuck after 1 step"), "{stderr}");
    assert!(
        stderr.contains("krs run: the end has no end document: `cells.status`: "),
        "{stderr}"
    );

    // An inconclusive halt: no end, nothing printed, no answer.
    let (code, stdout, stderr) = open(&[
        "--input",
        &format!("pgm={}", json!({"Open": {"a": 2}})),
        "--smt-resource-limit",
        "1",
        "--smt-retries",
        "0",
        "--output",
        "end",
    ]);
    assert_eq!((code, stdout.as_str()), (Some(3), ""), "{stderr}");
    assert!(
        stderr.contains("krs run: indeterminate after 0 steps"),
        "{stderr}"
    );
}
/// `krs run --output end` of a stopped run: the document names the stop rule by a name that
/// reads back as the rule's item, so it is equal to the case whose run stops there. A run that
/// does not name the rule it stopped after has an end whose class names no rule, which no
/// document states: refused at `rule`, exit 2, nothing printed.
#[test]
fn krs_run_output_end_names_a_stopped_end_s_rule() {
    let workspace = CompareWorkspace::new();
    let language = workspace.directory.path().join("language");
    let run = |arguments: &[&str]| workspace.krs("language", PACKAGE, "run", arguments);
    let inputs = reference_inputs(&json!({"Finish": {"value": 3}}));
    // A stopped end names its stop rule, by a name that reads back as the rule's item: equal
    // to the case whose run stops there.
    let plain = inputs
        .as_object()
        .unwrap()
        .iter()
        .map(|(name, document)| format!("{name}={document}"))
        .collect::<Vec<_>>();
    let stopped = |stops: &[&str]| {
        let mut arguments = plain
            .iter()
            .flat_map(|binding| ["--input", binding.as_str()])
            .collect::<Vec<_>>();
        arguments.extend(stops);
        arguments.extend(["--output", "end"]);
        run(&arguments)
    };
    let (code, stdout, stderr) = stopped(&["--stop-after", "crate::finish"]);
    assert_eq!(code, Some(0), "{stderr}");
    let end: Json = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        (&end["halt"], &end["rule"]),
        (&json!("stopped"), &json!("crate::finish")),
        "{end}"
    );
    fs::write(language.join("stopped.json"), &stdout).unwrap();
    fs::write(
        language.join("stopped-case.json"),
        json!({"inputs": inputs, "run": {"stop_after": ["crate::finish"]}}).to_string(),
    )
    .unwrap();
    let (code, compared, stderr) = workspace.compare(&["stopped.json", "stopped-case.json"]);
    assert_eq!(
        (code, compared.as_str()),
        (Some(0), "krs compare: equal\n"),
        "{stderr}"
    );
    // A run stopped after one of two rules does not name the rule it stopped after, so its end's
    // class names none and the end has no document: refused at `rule`, nothing printed.
    let two = [
        "--stop-after",
        "crate::finish",
        "--stop-after",
        "crate::toss_heads",
    ];
    let (code, stdout, stderr) = stopped(&two);
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{stderr}");
    assert!(stderr.contains("krs run: stopped after 1 step"), "{stderr}");
    assert!(
        stderr.contains("krs run: the end has no end document: `rule`: "),
        "{stderr}"
    );
    // A run that keeps its trace names the rule of its last step.
    let (code, stdout, stderr) = stopped(&[two.as_slice(), &["--trace"]].concat());
    assert_eq!(code, Some(0), "{stderr}");
    assert_eq!(
        stdout,
        fs::read_to_string(language.join("stopped.json")).unwrap()
    );
}

/// `krs run --output end` refuses a constraint on the end's state, which no document of values
/// states and no position holds, and writes the definition's console output to stderr, before
/// its own lines, so that stdout holds the end document alone.
#[test]
fn krs_run_output_end_refuses_a_constraint_and_keeps_the_console_off_stdout() {
    let workspace = CompareWorkspace::new();
    // A constraint on the state, which no document of values states and no position holds.
    let console = |arguments: &[&str]| workspace.krs("console", CONSOLE_PACKAGE, "run", arguments);
    let (code, stdout, stderr) = console(&["--input", r#"pgm={"Pick":[]}"#, "--output", "end"]);
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{stderr}");
    assert!(
        stderr.contains("krs run: the end has no end document: the run's end carries a constraint"),
        "{stderr}"
    );

    // The console output goes to stderr, before krs's own lines, so that stdout holds the end
    // document alone. A stdout stream cell holds K's stream state at an end, which has no
    // document at the cell's type, so this end is refused at the cell.
    let (code, stdout, stderr) = console(&["--input", r#"pgm={"Say":{"n":7}}"#, "--output", "end"]);
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{stderr}");
    assert!(
        stderr.starts_with("7krs run: stuck after 2 steps"),
        "{stderr}"
    );
    assert!(
        stderr.contains("krs run: the end has no end document: `cells.output[0]`: "),
        "{stderr}"
    );
}

/// The pair `index` of the batch below: case `c{i}` beside the next case, compared on `bus`
/// under the observer's `WithRead` (equal: `finish` leaves `bus` alone), or beside `end.toml`,
/// `finish(3)`'s end, on every cell, `bus` under the observer's `LogShape` (equal only for
/// `c3`). Every pair names the observer, and the 40 pairs name 20 cases.
fn batch_pair(index: usize, observer: &str) -> (Json, Vec<String>) {
    let case = index / 2;
    let left = format!("many.toml#c{case}");
    if index.is_multiple_of(2) {
        let right = format!("many.toml#c{}", (case + 1) % 20);
        (
            json!({
                "left": format!("../{left}"),
                "right": format!("../{right}"),
                "compare": ["bus"],
                "views": {"bus": "WithRead"},
                "observer": observer,
            }),
            vec![
                left,
                right,
                "--compare".into(),
                "bus".into(),
                "--view".into(),
                "bus=WithRead".into(),
                "--observer".into(),
                observer.into(),
            ],
        )
    } else {
        (
            json!({
                "left": format!("../{left}"),
                "right": "../end.toml",
                "views": {"bus": "LogShape"},
                "observer": observer,
            }),
            vec![
                left,
                "end.toml".into(),
                "--view".into(),
                "bus=LogShape".into(),
                "--observer".into(),
                observer.into(),
            ],
        )
    }
}

/// `krs compare --pairs FILE` compares every pair the document lists, its sides relative to the
/// document: 40 pairs over 20 cases under one observer load the definition and the observer once
/// per worker, prepare the observer once, and run each case once (the `krs-timings/1` spans
/// count them), and each pair's record is the document `krs compare` prints for that pair alone,
/// with its `pair`, in the pairs' order, then a summary; the exit status joins the pairs'. A
/// JSON pairs document reads alike, an expectation pair checks its side, and a pair that cannot
/// be read is refused in its own record, which makes the batch's status 2.
#[test]
fn krs_compare_pairs_runs_each_case_once_and_agrees_with_each_comparison_alone() {
    let workspace = CompareWorkspace::new();
    let language = workspace.directory.path().join("language");
    let cases = (0..20)
        .map(|case| {
            let pgm = json!({"Finish": {"value": case}});
            format!(
                "[[case]]\n{}",
                toml_table(&json!({"name": format!("c{case}"), "inputs": reference_inputs(&pgm)}))
            )
        })
        .collect::<Vec<_>>();
    fs::write(language.join("many.toml"), cases.join("\n")).unwrap();
    let observer = format!("{OBSERVER_PACKAGE}:main");
    let pairs = (0..40)
        .map(|index| batch_pair(index, &observer))
        .collect::<Vec<_>>();
    fs::create_dir(language.join("pairs")).unwrap();
    let document = pairs
        .iter()
        .map(|(pair, _)| format!("[[pair]]\n{}", toml_table(pair)))
        .collect::<Vec<_>>();
    fs::write(language.join("pairs/batch.toml"), document.join("\n")).unwrap();

    let timings = workspace.directory.path().join("timings.json");
    let timings_argument = timings.to_str().unwrap();
    let (code, stdout, stderr) = workspace.compare(&[
        "--pairs",
        "pairs/batch.toml",
        "--jobs",
        "2",
        "--output",
        "json",
        "--timings",
        timings_argument,
    ]);
    // 21 pairs are equal and 19 differ: a finding.
    assert_eq!(code, Some(1), "{stderr}");
    let lines = stdout.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 41, "{stdout}");
    let summary: Json = serde_json::from_str(lines[40]).unwrap();
    assert_eq!(
        summary,
        json!({
            "schema": "krs-compare/1",
            "summary": {"pairs": 40, "equal": 21, "differs": 19, "met": 0, "unmet": 0, "inconclusive": 0, "refused": 0},
            "status": 1,
        })
    );
    let timings: Json = serde_json::from_str(&fs::read_to_string(&timings).unwrap()).unwrap();
    let spans = |id: &str| {
        timings["spans"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|span| span["id"] == id)
            .count()
    };
    assert_eq!(spans("compare.run"), 20, "{timings}");
    assert_eq!(spans("compare.observer"), 1, "{timings}");
    assert!((1..=2).contains(&spans("compare.load")), "{timings}");
    assert!(
        (1..=2).contains(&spans("compare.observer_load")),
        "{timings}"
    );

    // Each record is the pair's own comparison, run alone; four processes at a time.
    let records = lines[..40]
        .iter()
        .map(|line| serde_json::from_str::<Json>(line).unwrap())
        .collect::<Vec<_>>();
    let indexed = records.iter().enumerate().collect::<Vec<_>>();
    std::thread::scope(|scope| {
        for chunk in indexed.chunks(10) {
            let (workspace, pairs) = (&workspace, &pairs);
            scope.spawn(move || {
                for &(index, record) in chunk {
                    let (pair, arguments) = &pairs[index];
                    let mut expected_pair = json!({"number": index + 1});
                    expected_pair["left"] = pair["left"].clone();
                    expected_pair["right"] = pair["right"].clone();
                    assert_eq!(record["pair"], expected_pair, "{record}");
                    let mut arguments = arguments.iter().map(String::as_str).collect::<Vec<_>>();
                    arguments.extend(["--output", "json"]);
                    let (code, stdout, stderr) = workspace.compare(&arguments);
                    let alone: Json = serde_json::from_str(&stdout)
                        .unwrap_or_else(|error| panic!("{error}: {stdout}{stderr}"));
                    let mut record = record.clone();
                    record.as_object_mut().unwrap().remove("pair");
                    assert_eq!(record, alone, "pair {}", index + 1);
                    let expected = i32::from(alone["verdict"] != "equal");
                    assert_eq!(code, Some(expected), "{stderr}");
                }
            });
        }
    });
    assert_eq!(records[7]["verdict"], "equal", "{}", records[7]);
    assert_eq!(
        records[1]["difference"]["path"], "k[0].Done.value",
        "{}",
        records[1]
    );
    compare_mixed_pairs(&workspace, &language);
}

/// A JSON pairs document: an expectation pair, a side that cannot be read, a pair with an
/// unknown key; the refused pairs join as 2, printed in order with the human lines, each headed by
/// its sides and the compared cells, views and observer it names. A document that lists no pair is no batch.
fn compare_mixed_pairs(workspace: &CompareWorkspace, language: &Path) {
    fs::write(
        language.join("pairs/mixed.json"),
        json!({"pair": [
            {"expect": "../expect.json", "actual": "../many.toml#c3"},
            {"left": "../missing.json", "right": "../end.toml"},
            {"left": "../end.toml", "right": "../end.toml", "views": {"bus": "LogShape"}, "observe": "x"},
            {"left": "../end.toml", "right": "../many.toml#c3"},
            {"left": "../end.toml", "right": "../end.toml", "compare": ["k", "pc"], "views": {"bus": "LogShape"}, "observer": "p:two", "observe": "x"},
        ]})
        .to_string(),
    )
    .unwrap();
    let (code, stdout, stderr) = workspace.compare(&["--pairs", "pairs/mixed.json", "--jobs", "1"]);
    assert_eq!(code, Some(2), "{stderr}");
    let lines = stdout.lines().collect::<Vec<_>>();
    assert_eq!(
        lines[0], "pair 1 (--expect ../expect.json, ../many.toml#c3): expectation met",
        "{stdout}"
    );
    assert!(
        lines[1].starts_with("pair 2 (../missing.json, ../end.toml): refused: could not read `"),
        "{stdout}"
    );
    assert_eq!(
        lines[2],
        "pair 3 (../end.toml, ../end.toml, --view bus=LogShape): refused: `observe`: a pair holds `left`, `right`, `compare`, `views` and `observer`, or `expect` and `actual`",
        "{stdout}"
    );
    assert_eq!(
        lines[3], "pair 4 (../end.toml, ../many.toml#c3): equal",
        "{stdout}"
    );
    // The compared cells and the observer change the question too: the header names them.
    assert_eq!(
        lines[4],
        "pair 5 (../end.toml, ../end.toml, --compare k,pc, --view bus=LogShape, --observer p:two): refused: `observe`: a pair holds `left`, `right`, `compare`, `views` and `observer`, or `expect` and `actual`",
        "{stdout}"
    );
    assert_eq!(
        lines[5],
        "krs compare: 5 pairs: 1 equal, 0 differs, 1 met, 0 unmet, 0 inconclusive, 3 refused",
        "{stdout}"
    );
    assert_eq!(lines.len(), 6, "{stdout}");
    let (code, stdout, stderr) =
        workspace.compare(&["--pairs", "pairs/mixed.json", "--output", "json"]);
    assert_eq!(code, Some(2), "{stderr}");
    let refused: Json = serde_json::from_str(stdout.lines().nth(2).unwrap()).unwrap();
    assert_eq!(
        refused,
        json!({
            "schema": "krs-compare/1",
            "verdict": "refused",
            "reason": "`observe`: a pair holds `left`, `right`, `compare`, `views` and `observer`, or `expect` and `actual`",
            "pair": {"number": 3, "left": "../end.toml", "right": "../end.toml"},
        })
    );

    fs::write(language.join("pairs/empty.toml"), "pair = []\n").unwrap();
    let (code, _, stderr) = workspace.compare(&["--pairs", "pairs/empty.toml"]);
    assert_eq!(code, Some(2), "{stderr}");
    assert!(
        stderr.contains("the pairs document `pairs/empty.toml` lists no pair under `pair`"),
        "{stderr}"
    );
}
