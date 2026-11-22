//! `krs kink run` on mutations whose sentences the re-derivation lifts only where it reads a map
//! pattern joined with its rest, or where it reads the cells a rule outside every instance
//! mentions by name rather than by position.
//!
//! KRS emits `k::map![s -> 0, rest @ ..]` as `S:Int |-> 0 Rest:Map`, the items juxtaposed with
//! the rest, and a mutation of any part of a clause holding one is judged by lifting that
//! juxtaposition back into the map pattern it reads. A rule whose cells lie in no instance names
//! each at the top, in clause order, so a mutation that also writes a cell the rule does not
//! mention, or no longer mentions one, is the emission of the source with that field added or
//! removed.
//!
//! The machine holds two slots, free (0) at the start. `grab(s)` grabs a free slot and logs it,
//! `take(s)` removes a grabbed slot, and each is skipped (`owise`) where it does not apply.
//! `krs emit-k` prints `grab` as
//! `<log> L:List => L:List ListItem(logged ( S:Int )) </log>` beside
//! `<slots> S:Int |-> 0 Rest:Map => Rest:Map [ S:Int <- 1 ] </slots>`, and `take`'s map clause as
//! `<slots> S:Int |-> 1 Rest:Map => Rest:Map </slots>`.

#![cfg(feature = "kink")]

use std::fs;
use std::path::Path;
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::Value;

const PACKAGE: &str = "krs-cli-kink-lift-footprint";

const LIBRARY: &str = r#"use k::KItem;
use k::builtin::{Int, KSequence, List, Map, list};

k::sorts! {
    Op: KItem;
}

#[k::constructors(sort = Op, result = KResult)]
#[k::precedence(atom (Grab, Take, Logged, Stop) > right seq (Then))]
pub enum Ops {
    #[k::syntax("grab({slot})")]
    Grab { slot: Int },
    #[k::syntax("take({slot})")]
    Take { slot: Int },
    #[k::syntax("logged({slot})")]
    Logged { slot: Int },
    #[k::syntax("stop")]
    Stop(),
    #[k::syntax("{first} ; {second}")]
    Then { first: Op, second: Op },
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    /// Each slot, 0 when free and 1 when grabbed; a taken slot is gone.
    #[k::cell]
    pub slots: Map<Int, Int>,
    /// One entry per grab.
    #[k::cell]
    pub log: List<Op>,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Op) -> Self {
        Self {
            k: k::k![pgm],
            slots: k::map![0 -> 0, 1 -> 0],
            log: list::empty(),
        }
    }
}

k::rules! {
    for Machine;
    use Ops::*;

    then: { k: [Then(a, b), ..] } => { k: [a, b, ..] };
    stop: { k: [Stop(), ..] } => { k: [..] };
    grab: { k: [Grab(s), ..], log: l, slots: k::map![s -> 0, rest @ ..] }
        => { k: [..], log: [..l, Logged(s)], slots: k::map![s -> 1, ..rest] };
    #[k::rule(owise)]
    reject_grab: { k: [Grab(s), ..] } => { k: [..] };
    take: { k: [Take(s), ..], slots: k::map![s -> 1, rest @ ..] } => { k: [..], slots: rest };
    #[k::rule(owise)]
    reject_take: { k: [Take(s), ..] } => { k: [..] };
}
"#;

/// The programs, each ended by `stop`, and the one projection over the slots and the log.
const FLOW: &str = r#"[budget]
time_ms = 600000

[stop]
after = ["crate::stop"]
count = 1

[[projection]]
name = "state"
compare = ["slots", "log"]

[[program]]
id = "missing"
file = "cases/missing.pgm"

[[program]]
id = "twice"
file = "cases/twice.pgm"

[[program]]
id = "take"
file = "cases/take.pgm"
"#;

/// The mutations: two the lift now reads through a map pattern's rest, then the shapes it still
/// refuses.
const SLOTS: &str = r#"[[mutation]]
id = "grabs-a-grabbed-slot"
misunderstanding = "a slot is grabbed whatever it holds"

  [[mutation.edit]]
  rule = "grab"
  find = "S:Int |-> 0 Rest:Map"
  replace = "S:Int |-> _:Int Rest:Map"

[[mutation]]
id = "take-keeps-slot"
misunderstanding = "a taken slot stays, grabbed"

  [[mutation.edit]]
  rule = "take"
  find = "=> Rest:Map </slots>"
  replace = "=> Rest:Map [ S:Int <- 1 ] </slots>"

[[mutation]]
id = "two-rests"
misunderstanding = "a map pattern has two rests"

  [[mutation.edit]]
  rule = "grab"
  find = "S:Int |-> 0 Rest:Map"
  replace = "S:Int |-> 0 Rest:Map Other:Map"

[[mutation]]
id = "joined-result"
misunderstanding = "a result joins the grabbed slot with the rest"

  [[mutation.edit]]
  rule = "grab"
  find = "Rest:Map [ S:Int <- 1 ]"
  replace = "S:Int |-> 1 Rest:Map"
"#;

/// The mutations of the cells a rule mentions: a clause added to a rule outside every instance,
/// one dropped, and a cell named twice, which no source writes.
const FOOTPRINT: &str = r#"[[mutation]]
id = "rejection-logs"
misunderstanding = "a skipped grab is logged too"

  [[mutation.edit]]
  rule = "reject-grab"
  find = "<k> grab ( S:Int ) => .K ... </k>"
  replace = "<k> grab ( S:Int ) => .K ... </k> <log> L:List => L:List ListItem(logged ( S:Int )) </log>"

[[mutation]]
id = "grab-forgets-log"
misunderstanding = "a grab is not logged"

  [[mutation.edit]]
  rule = "grab"
  find = "<log> L:List => L:List ListItem(logged ( S:Int )) </log>"
  replace = ""

[[mutation]]
id = "named-twice"
misunderstanding = "a rule names the log twice"

  [[mutation.edit]]
  rule = "reject-grab"
  find = "<k> grab ( S:Int ) => .K ... </k>"
  replace = "<k> grab ( S:Int ) => .K ... </k> <log> L:List </log> <log> M:List </log>"
"#;

struct Package {
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Package {
    fn new() -> Self {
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
                "[package]\nname = \"{PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"LIFT-FOOTPRINT\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
                serde_json::to_string(krs.to_str().unwrap()).unwrap(),
            ),
        );
        package.write(
            "kink/FLOW.toml",
            &format!(
                "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n{FLOW}"
            ),
        );
        package.write("kink/cases/twice.pgm", "grab(0) ; grab(0) ; stop\n");
        package.write("kink/cases/take.pgm", "grab(0) ; take(0) ; stop\n");
        package.write("kink/cases/missing.pgm", "grab(5) ; stop\n");
        package.write("kink/mutations/slots.toml", SLOTS);
        package.write("kink/mutations/footprint.toml", FOOTPRINT);
        package
    }

    fn write(&self, relative: &str, contents: &str) {
        let path = self.directory.path().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    /// `krs kink run --full`, which exits with `status`.
    fn run(&self, status: i32) -> Value {
        let mut process = krs_command!();
        fixture_build_env(&mut process, self.target.path());
        process
            .current_dir(self.directory.path())
            .args(["kink", "run", "--full", "--corpus", "kink"])
            .args(["--package", PACKAGE, "--definition", "main"]);
        let output = process.output().unwrap();
        let document = json_of(&output);
        assert_eq!(output.status.code(), Some(status), "{document:#}");
        document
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

/// Each row as `(id, status, reason, killer)`.
fn verdicts(document: &Value) -> Vec<(String, String, Option<String>, Option<String>)> {
    document["mutations"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .map(|row| {
            (
                row["id"].as_str().unwrap().to_owned(),
                row["status"].as_str().unwrap().to_owned(),
                row["reason"].as_str().map(str::to_owned),
                row["killer"].as_str().map(str::to_owned),
            )
        })
        .collect()
}

fn verdict(
    id: &str,
    status: &str,
    reason: Option<&str>,
    killer: Option<&str>,
) -> (String, String, Option<String>, Option<String>) {
    (
        id.to_owned(),
        status.to_owned(),
        reason.map(str::to_owned),
        killer.map(str::to_owned),
    )
}

/// The detail of the row `id`.
fn detail<'d>(document: &'d Value, id: &str) -> &'d str {
    document["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["id"] == id)
        .and_then(|row| row["detail"].as_str())
        .unwrap_or_else(|| panic!("{id}: {document:#}"))
}

/// A mutation of a clause whose map pattern is joined with its rest is judged, wherever the edit
/// stands in the clause, and so is one that adds or drops a clause of a rule outside every
/// instance; the case that witnesses each kills it:
///
/// - `grabs-a-grabbed-slot` matches any value at the grabbed key (`S:Int |-> _:Int Rest:Map`),
///   what `k::map![s -> _, rest @ ..]` emits: the second `grab(0)` of `twice` grabs the slot again
///   and logs it twice.
/// - `take-keeps-slot` writes the key back over the rest (`Rest:Map [ S:Int <- 1 ]`), what
///   `slots: k::map![s -> 1, ..rest]` emits on the right: the edit is in the result, and the
///   clause's pattern, read as `take`'s own, is lifted with it. `take` ends with slot 0 still
///   held.
/// - `rejection-logs` adds a `<log>` clause after `reject-grab`'s `<k>` clause, what
///   `reject_grab: { k: [Grab(s), ..], log: l } => { k: [..], log: [..l, Logged(s)] }` emits:
///   `missing` grabs a slot there is none of, and the skipped grab is logged.
/// - `grab-forgets-log` drops `grab`'s `<log>` clause, what `grab` without its `log` fields emits:
///   `twice` grabs slot 0 and logs nothing.
///
/// What the lift cannot read stays refused: a map joined with two rests, which no pattern writes;
/// one in a result, where only a pattern joins items with a rest; a cell named twice.
#[test]
fn a_maps_rest_and_the_cells_of_a_rule_outside_every_instance_are_lifted() {
    let package = Package::new();
    let document = package.run(2);
    assert_eq!(
        verdicts(&document),
        [
            verdict("footprint/rejection-logs", "killed", None, Some("missing")),
            verdict("footprint/grab-forgets-log", "killed", None, Some("twice")),
            verdict(
                "footprint/named-twice",
                "invalid-mutation",
                Some("not-judged"),
                None
            ),
            verdict("slots/grabs-a-grabbed-slot", "killed", None, Some("twice")),
            verdict("slots/take-keeps-slot", "killed", None, Some("take")),
            verdict(
                "slots/two-rests",
                "invalid-mutation",
                Some("not-judged"),
                None
            ),
            verdict(
                "slots/joined-result",
                "invalid-mutation",
                Some("not-judged"),
                None
            ),
        ],
        "{document:#}"
    );
    assert!(
        detail(&document, "footprint/named-twice")
            .ends_with("the edit changes the cells the rule mentions; it is not judged"),
        "{document:#}"
    );
    assert!(
        detail(&document, "slots/two-rests").ends_with(
            "the check does not read a map joined with two or more terms other than an item"
        ),
        "{document:#}"
    );
    assert!(
        detail(&document, "slots/joined-result").ends_with(
            "no authored syntax writes a map joined with a term other than an item outside a \
             pattern (only a pattern joins a map's items with its rest)"
        ),
        "{document:#}"
    );
}
