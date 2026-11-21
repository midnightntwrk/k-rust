//! `krs kink run` on a KRS machine whose event log the rules only append to (Foldiboy round 3,
//! R3-4, end to end): KRS lowers `log: [..log, Event::Read { .. }]` on a `#[k::cell]
//! List<BusEvent>` field to a rule that holds the log cell's content as a variable and puts it
//! back with one item appended, which k-rust finds to be a cell no step reads
//! (k-rust-backend `rewrite::unread_cells`). A mutant that loops forever while it emits on a
//! per-instruction channel and appends to the log then returns, once its channel is settled
//! (kink-campaign `observation`, "Cycles"): its run has no end.
//!
//! `krs emit-k` prints `step` as `<log> Log:List => Log:List ListItem(read ( Pc:Int )) </log>`,
//! which compiles to `<log>(VarLog:SortList{})` on the left and
//! `<log>(_List_(VarLog, ListItem(inj{SortBusEvent{}, SortKItem{}}(eventRead(VarPc)))))` on the
//! right: the builtin, total list concatenation with one item, the log never tested, named in a
//! condition or handed to a function; `finish` leaves the cell to its frame.
//!
//! The machine starts at `pc = 0`; `step` moves `pc` up by one, appending `read(pc)` to `log`,
//! while `pc < 5`, and `finish` ends the run at 5. The channel `boundary` reads `pc` after each
//! `step` (every event an element), so the baseline's holds 1, 2, 3, 4, 5, closed by its end.
//! The mutation `wraps` makes `step` move `pc` modulo 3: the mutant runs 1, 2, 0, 1, 2, 0, ...
//! forever, appending to `log` at every step.

#![cfg(feature = "kink")]

use std::fs;
use std::path::Path;
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::Value;

const PACKAGE: &str = "krs-cli-kink-unread-log";

const LIBRARY: &str = r##"use k::builtin::{Bool, Int, KSequence, List};
use k::{KItem, Term};

k::sorts! {
    Op: KItem;
    BusEvent;
}

#[k::constructors(sort = Op, result = k::KResult)]
pub enum Step {
    #[k::syntax("#boundary")]
    Boundary,
    #[k::syntax("#done")]
    Done,
}

/// One bus cycle, as the log records it.
#[k::constructors(sort = BusEvent, result = k::KResult)]
pub enum Event {
    #[k::syntax("read({addr})")]
    Read { addr: Int },
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub pc: Int,
    /// One event per step since the start: appended to, never read by a rule.
    #[k::cell]
    pub log: List<BusEvent>,
}

impl Machine {
    #[k::init]
    pub fn init(start: Int) -> Self {
        Self {
            k: k::k![Step::Boundary],
            pc: start,
            log: [],
        }
    }
}

/// Whether the address is past the fourth: a stop condition of `pc` alone.
#[k::function(total, internal)]
pub fn Late(pc: Term<Int>) -> Term<Bool> {
    pc >= 4
}

k::rules! {
    for Machine;

    #[k::requires(pc < 5)]
    step: { k: [Step::Boundary, ..], pc, log } => {
        k: [Step::Boundary, ..],
        pc: pc + 1,
        log: [..log, Event::Read { addr: pc }],
    };

    #[k::requires(pc >= 5)]
    finish: { k: [Step::Boundary, ..], pc } => { k: [Step::Done, ..] };
}
"##;

/// The channel per instruction, and the two projections: `pc`, an `end` projection reading no
/// channel (the program's stop set is then empty, so the request goes on past its first
/// difference), and the definition metric `boundary`.
const OBSERVED: &str = "[[observe.point]]\nname = \"boundary\"\nafter = [\"crate::step\"]\n\
     cells = [\"pc\"]\nstutter = \"count\"\n\n\
     [[projection]]\nname = \"pc\"\ncompare = [\"pc\"]\n\n\
     [[projection]]\nname = \"boundary\"\nkind = \"metric\"\nsource = \"definition\"\n\
     count = { channel = \"boundary\" }\ndirection = \"lower\"\n";

/// The mutation: `step` moves `pc` modulo 3.
const MUTATIONS: &str = "[[mutation]]\nid = \"wraps\"\nmisunderstanding = \"pc wraps at 3\"\n\n  \
     [[mutation.edit]]\n  rule = \"step\"\n  find = \"Pc:Int +Int 1\"\n  \
     replace = \"(Pc:Int +Int 1) modInt 3\"\n";

/// The package, with one corpus per entry of `corpora` (its directory and what its `FLOW.toml`
/// adds to [`OBSERVED`]), each of the program `start` from `pc = 0` and the mutation `wraps`.
struct Package {
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Package {
    fn new(corpora: &[(&str, &str)]) -> Self {
        let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../krs")
            .canonicalize()
            .unwrap();
        let package = Self {
            directory: temp_dir(),
            target: shared_fixture_target(),
        };
        package.write("src/lib.rs", LIBRARY);
        package.write(
            "Cargo.toml",
            &format!(
                "[package]\nname = \"{PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"UNREAD-LOG\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
                serde_json::to_string(krs.to_str().unwrap()).unwrap(),
            ),
        );
        for (corpus, extra) in corpora {
            package.write(
                &format!("{corpus}/FLOW.toml"),
                &format!(
                    "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n\
                     [budget]\ntime_ms = 600000\n\n{extra}[[program]]\ncases = \"cases/*.toml\"\n\n\
                     {OBSERVED}"
                ),
            );
            package.write(
                &format!("{corpus}/cases/start.toml"),
                "[inputs]\nstart = 0\n",
            );
            package.write(&format!("{corpus}/mutations/step.toml"), MUTATIONS);
        }
        package
    }

    fn write(&self, relative: &str, contents: &str) {
        let path = self.directory.path().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    /// `krs kink run --corpus CORPUS`.
    fn run(&self, corpus: &str) -> Value {
        let mut process = krs_command!();
        fixture_build_env(&mut process, self.target.path());
        process
            .current_dir(self.directory.path())
            .args(["kink", "run", "--corpus", corpus])
            .args(["--package", PACKAGE, "--definition", "main"]);
        json_of(&process.output().unwrap())
    }
}

fn json_of(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "stdout is not JSON ({error}):\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

/// The one row's `projections` as `(name, status, reason)`.
fn projections(document: &Value) -> Vec<(String, String, Option<String>)> {
    let rows = document["mutations"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"));
    assert_eq!(rows.len(), 1, "{document:#}");
    rows[0]["projections"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .map(|status| {
            (
                status["name"].as_str().unwrap().to_owned(),
                status["status"].as_str().unwrap().to_owned(),
                status["reason"].as_str().map(str::to_owned),
            )
        })
        .collect()
}

fn status(name: &str, status: &str, reason: Option<&str>) -> (String, String, Option<String>) {
    (
        name.to_owned(),
        status.to_owned(),
        reason.map(str::to_owned),
    )
}

/// The row is killed at `boundary`'s first difference (0 against 3, at index 2). Past it, the
/// mutant's sixth element passes the baseline's count of 5 (the metric is killed there, R3-1),
/// the channel is settled, its further elements add nothing to the probe's progress, and with
/// `log` blanked, since no rule reads it and no channel does, the path returns: its run has no
/// end, so `pc` compares the empty set of ends with the baseline's end and kills, the request
/// cut by nothing (no `cut_past`).
///
/// Control (`read`): a log channel of `[observe]` reading `log` protects it, the states are
/// compared with the log as it is, and none recurs: the work bound cuts the request past its
/// first difference, `pc` is `unknown` with that reason (R3-2), and the metric is still killed at
/// the pass.
///
/// `[stop] when` (`stopped`): a stop after `finish` where `Late` holds of `pc`. The baseline stops
/// there; the mutant never arrives. The condition reads `pc` alone (`cells = ["pc"]`), which it
/// declares to k-rust (`StopCondition::read_cells`), so the run still blanks `log` and the mutant
/// returns as without the stop: `pc` is killed by its return.
#[test]
fn a_krs_loop_appending_to_an_unread_log_returns_once_its_channel_is_settled() {
    let package = Package::new(&[
        ("plain", ""),
        (
            "read",
            "[[observe.log]]\nname = \"bus\"\ncell = \"log\"\n\n",
        ),
        (
            "stopped",
            "[stop]\nafter = [\"crate::finish\"]\nwhen = { function = \"Late\", cells = [\"pc\"] }\n\n",
        ),
    ]);
    for corpus in ["plain", "stopped"] {
        let document = package.run(corpus);
        assert_eq!(
            projections(&document),
            [
                status("pc", "killed", None),
                status("boundary", "killed", None)
            ],
            "{corpus}: {document:#}"
        );
        let row = &document["mutations"][0];
        assert_eq!(row["status"], "killed", "{corpus}: {row:#}");
        let entry = &row["executed"][0];
        assert_eq!(
            entry["slots"]["observations"]["position"]["channel"], "boundary",
            "{corpus}: {row:#}"
        );
        assert_eq!(entry.get("cut_past"), None, "{corpus}: {row:#}");
    }
    let read = package.run("read");
    let projected = projections(&read);
    assert_eq!(projected[1], status("boundary", "killed", None), "{read:#}");
    assert_eq!(
        (&projected[0].0, &projected[0].1),
        (&"pc".to_owned(), &"unknown".to_owned()),
        "{read:#}"
    );
    let reason = projected[0]
        .2
        .as_deref()
        .unwrap_or_else(|| panic!("{read:#}"));
    assert!(reason.starts_with("the work bound ("), "{reason}");
    assert!(
        reason.ends_with(
            "polls) cut the mutant's run of `cases/start.toml` past its first difference at \
             `boundary` 2"
        ),
        "{reason}"
    );
    assert_eq!(
        read["mutations"][0]["executed"][0]["cut_past"]["by"], "work-bound",
        "{read:#}"
    );
}
