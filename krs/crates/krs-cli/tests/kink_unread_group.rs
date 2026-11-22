//! `krs kink run` and `krs kink check` on a KRS machine whose event log lies in a nested cell
//! group beside a holder rule that reads a cell of the group and writes none of them (Foldiboy
//! round 4, R4-1 and R4-2, end to end; `kink_unread_log` is the flat shape).
//!
//! The configuration holds `cpu: Cpu` (`#[k::cell(nested)]`), a cell group of `k`, `pc` and the
//! log `bus`, beside `requests`. `Cpu`'s rules `step` and `finish` are `kink_unread_log`'s. The
//! holder's rule `deliver` (priority 10, as Foldiboy's `deliver_request`) reads `k` inside the
//! group and takes a request from `requests`, writing no cell of the group: KRS emits it as
//! `<k> #boundary ... </k> <requests> ListItem(_) Rest => Rest </requests>`, and k-rust's frontend
//! puts the unchanged `<cpu>` back through an alias (`kompile.terms.minimize`): the left-hand side
//! holds `\and{SortCpuCell}(<cpu>(<k>(..), _, _, _:SortBusCell), _Gen0:SortCpuCell)` and the right
//! `_Gen0`. Before R4-1 k-rust's unread-cell analysis classified no conjunction on a cell's path,
//! so this rule, which never fires (no case requests anything), kept `bus` and no return was
//! recognized; it now walks both conjuncts and finds `bus` unread.
//!
//! The channel `boundary` reads `cpu.pc` after each `step`; the mutation `wraps` makes `step` move
//! `pc` modulo 3, so the mutant loops forever appending to `bus`.

#![cfg(feature = "kink")]

use std::fs;
use std::path::Path;
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::Value;

const PACKAGE: &str = "krs-cli-kink-unread-group";

const LIBRARY: &str = r##"use k::builtin::{Int, KSequence, List};
use k::KItem;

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

/// The CPU: a cell group the configuration holds.
#[k::cell]
pub struct Cpu {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub pc: Int,
    /// One event per step since the start: appended to, never read by a rule.
    #[k::cell]
    pub bus: List<BusEvent>,
}

#[k::configuration]
pub struct Machine {
    #[k::cell(nested)]
    pub cpu: Cpu,
    /// Requests from outside the CPU, which `deliver` takes at a boundary.
    #[k::cell]
    pub requests: List<Int>,
}

impl Machine {
    #[k::init]
    pub fn init(start: Int) -> Self {
        Self {
            cpu: Cpu {
                k: k::k![Step::Boundary],
                pc: start,
                bus: [],
            },
            requests: [],
        }
    }
}

k::rules! {
    for Cpu;

    #[k::requires(pc < 5)]
    step: { k: [Step::Boundary, ..], pc, bus } => {
        k: [Step::Boundary, ..],
        pc: pc + 1,
        bus: [..bus, Event::Read { addr: pc }],
    };

    #[k::requires(pc >= 5)]
    finish: { k: [Step::Boundary, ..], pc } => { k: [Step::Done, ..] };
}

k::rules! {
    for Machine;

    /// Takes a request at a boundary, reading `k` inside the group and writing none of its cells.
    #[k::rule(priority = 10)]
    deliver: {
        k: [Step::Boundary, ..],
        requests: [_, rest @ ..],
    } => {
        requests: rest,
    };
}
"##;

/// The channel per instruction and the `end` projection `pc`, which reads no channel.
const OBSERVED: &str = "[[observe.point]]\nname = \"boundary\"\nafter = [\"crate::step\"]\n\
     cells = [\"cpu.pc\"]\nstutter = \"count\"\n\n\
     [[projection]]\nname = \"pc\"\ncompare = [\"cpu.pc\"]\n";

/// The mutation: `step` moves `pc` modulo 3.
const MUTATIONS: &str = "[[mutation]]\nid = \"wraps\"\nmisunderstanding = \"pc wraps at 3\"\n\n  \
     [[mutation.edit]]\n  rule = \"step\"\n  find = \"Pc:Int +Int 1\"\n  \
     replace = \"(Pc:Int +Int 1) modInt 3\"\n";

struct Package {
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Package {
    /// The package, with one corpus per entry of `corpora` (its directory and what its
    /// `FLOW.toml` adds to [`OBSERVED`]), each of the program `start` from `pc = 0` and the
    /// mutation `wraps`.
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
                "[package]\nname = \"{PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"UNREAD-GROUP\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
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

    /// `krs kink VERB --corpus CORPUS`.
    fn kink(&self, verb: &str, corpus: &str) -> Value {
        let mut process = krs_command!();
        fixture_build_env(&mut process, self.target.path());
        process
            .current_dir(self.directory.path())
            .args(["kink", verb, "--corpus", corpus])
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

/// The `cycle_cells` entry of the cell named `cell` (its K name).
fn cycle_cell<'d>(document: &'d Value, cell: &str) -> &'d Value {
    document["cycle_cells"]["cells"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|entry| entry["cell"] == cell)
        .unwrap_or_else(|| panic!("no cycle cell `{cell}`: {document:#}"))
}

/// R4-1: in `plain`, `bus` is blanked though `deliver` holds `<cpu>` by an alias, so the mutant's
/// loop returns once `boundary` is settled: `pc` compares the empty set of ends with the
/// baseline's end and kills, the request cut by nothing (no `cut_past`). In the control `read`, a
/// log channel on `cpu.bus` keeps it, no state recurs, and the work bound cuts the request: `pc`
/// is `unknown`.
///
/// R4-2: the run and check documents' `cycle_cells` list `bus` as `blanked` in `plain` and as
/// `kept` in `read` by the log `bus` and by krs's observer functions (which read a log's elements
/// from its cell), and `requests` as `read` by `deliver`, whose left-hand side
/// holds a pattern at its content; `krs_cell` names each by its declared path and `krs_rule` names
/// the rule by its KRS item.
#[test]
fn a_loop_appending_to_a_log_inside_a_cell_group_returns_beside_a_holder_rule() {
    let package = Package::new(&[
        ("plain", ""),
        (
            "read",
            "[[observe.log]]\nname = \"bus\"\ncell = \"cpu.bus\"\n\n",
        ),
    ]);
    let plain = package.kink("run", "plain");
    let row = &plain["mutations"][0];
    assert_eq!(row["status"], "killed", "{row:#}");
    assert_eq!(row["projections"][0]["name"], "pc", "{row:#}");
    assert_eq!(row["projections"][0]["status"], "killed", "{row:#}");
    assert_eq!(row["executed"][0].get("cut_past"), None, "{row:#}");
    let bus = cycle_cell(&plain, "bus");
    assert_eq!(bus["status"], "blanked", "{plain:#}");
    assert_eq!(bus["krs_cell"], "cpu.bus", "{plain:#}");
    let requests = cycle_cell(&plain, "requests");
    assert_eq!(requests["status"], "read", "{plain:#}");
    assert_eq!(requests["reader"]["kind"], "rule", "{requests:#}");
    assert_eq!(requests["reader"]["clause"], "pattern", "{requests:#}");
    assert_eq!(requests["reader"]["at"], "content", "{requests:#}");
    assert!(
        requests["reader"]["rule_label"]
            .as_str()
            .is_some_and(|label| label.ends_with("deliver")),
        "{requests:#}"
    );
    assert!(requests["reader"]["krs_rule"].is_object(), "{requests:#}");
    assert_eq!(plain["cycle_cells"]["cycle_states"], 4096, "{plain:#}");

    let read = package.kink("run", "read");
    let row = &read["mutations"][0];
    assert_eq!(row["projections"][0]["status"], "unknown", "{row:#}");
    assert_eq!(
        row["executed"][0]["cut_past"]["by"], "work-bound",
        "{row:#}"
    );
    let bus = cycle_cell(&read, "bus");
    assert_eq!(bus["status"], "kept", "{read:#}");
    assert_eq!(
        bus["kept_by"],
        serde_json::json!([
            {"kind": "log", "channel": "bus", "cell": "bus", "krs_cell": "cpu.bus"},
            {"kind": "observer-functions", "cell": "bus", "krs_cell": "cpu.bus"},
        ]),
        "{read:#}"
    );

    let check = package.kink("check", "plain");
    assert_eq!(check["cycle_cells"], plain["cycle_cells"], "{check:#}");
}
