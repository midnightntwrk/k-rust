//! A run that stops at an open point (k-rust's reading modes). kink asks for strict readings on
//! every request (kink-native `execution::request`). A step whose successors depend on a
//! parameter of KCore's registry that K's text leaves open then takes no reading of it, and its
//! leaf is `Indeterminate`, so the path is incomplete.
//!
//! - A mutant whose end is open is no kill on that program: the row is `unknown`, and the
//!   executed entry's cause names the parameter (`a_mutant_whose_end_is_open_...`).
//! - A difference the mutant settled before the open point still kills: here an observed
//!   channel's element, as any incomplete run's observed prefix does
//!   (`a_difference_settled_before_the_open_point_still_kills`).
//! - A final configuration settled on another path is no one-sided kill. The one-sided rule
//!   (kink-campaign `OneSided`) reads only a run whose one incomplete leaf is its work-bound
//!   last one (`a_settled_end_beside_an_open_path_is_no_one_sided_kill`).
//!
//! The fixture's open point is `mint-literal-out-of-range` (kk:t427). The rules on `mid` test
//! `511p8 ==K 255p8`: 511 is outside an 8-bit machine integer's range, so whether the literal
//! denotes its residue 255 is open, and strict mode tries neither rule. The machine-integer sort
//! `MInt{8}` is parametric, so the K front end needs Z3's sort inference: the tests run under
//! the Z3 profile.
#![cfg(feature = "z3")]

use kink_flow::{
    FlowManifest, MutationList,
    search::{RunOptions, run},
};
use serde_json::Value;
use std::{fs, path::Path, path::PathBuf};

/// `mid(I)`'s two rules, each guarded by the open literal: no step from `mid(I)` is decided.
const OPEN_RULES: &str = "  rule [a]: <k> mid(I:Int) => I ...</k> requires 511p8 ==K 255p8\n  \
                          rule [b]: <k> mid(_:Int) => 0 ...</k> requires notBool (511p8 ==K \
                          255p8)\n";

/// `go(5)` steps to `keep(5)` and ends in 5. `to-open` makes it step to `mid(5)`, whose end is
/// open. `to-fork` makes it step to `fork(5)`, which ends in 9 on one path and steps to `mid(5)`
/// on the other.
fn ends() -> (String, String, String) {
    let flow = "[spec]\nentry = \"open.k\"\nmain_module = \"OPEN\"\nsyntax_module = \
                \"OPEN-SYNTAX\"\n\n[[program]]\nid = \"five\"\nfile = \"programs/five.open\"\n";
    let specification = format!(
        "{}  syntax Exp ::= keep(Int) | mid(Int) | fork(Int)\n  rule [go]: <k> go(I:Int) => \
         keep(I) ...</k>\n  rule [keep]: <k> keep(I:Int) => I ...</k>\n  rule [fork-mid]: <k> \
         fork(I:Int) => mid(I) ...</k>\n  rule [fork-nine]: <k> fork(_:Int) => 9 ...</k>\n\
         {OPEN_RULES}endmodule\n",
        header("")
    );
    let mutations = "[[mutation]]\nid = \"to-open\"\nmisunderstanding = \"a test mutation\"\n  \
                     [[mutation.edit]]\n  rule = \"go\"\n  find = \"keep(I)\"\n  replace = \
                     \"mid(I)\"\n\n[[mutation]]\nid = \"to-fork\"\nmisunderstanding = \"a test \
                     mutation\"\n  [[mutation.edit]]\n  rule = \"go\"\n  find = \"keep(I)\"\n  \
                     replace = \"fork(I)\"\n";
    (flow.to_owned(), specification, mutations.to_owned())
}

/// `go(5)` appends 5 to the observed log `out`, passes the point `said` and ends in 5.
/// `say-louder` makes it append 6, pass `said` and step to `mid(5)`, whose end is open.
fn channel() -> (String, String, String) {
    let flow = "[spec]\nentry = \"open.k\"\nmain_module = \"OPEN\"\nsyntax_module = \
                \"OPEN-SYNTAX\"\n\n[[observe.point]]\nname = \"said\"\nbefore = [\"OPEN.keep\", \
                \"OPEN.settle\"]\nstutter = \"collapse\"\n\n[[observe.log]]\nname = \"out\"\ncell = \
                \"out\"\nat = [\"said\"]\n\n[[program]]\nid = \"five\"\nfile = \
                \"programs/five.open\"\n";
    let specification = format!(
        "{}  syntax Exp ::= say(Int) | loud(Int) | keep(Int) | settle(Int) | mid(Int)\n  rule \
         [go]: <k> go(I:Int) => say(I) ...</k>\n  rule [say]: <k> say(I:Int) => keep(I) ...</k> \
         <out> L => L ListItem(I) </out>\n  rule [loud]: <k> loud(I:Int) => settle(I) ...</k> \
         <out> L => L ListItem(I +Int 1) </out>\n  rule [keep]: <k> keep(I:Int) => I ...</k>\n  \
         rule [settle]: <k> settle(I:Int) => mid(I) ...</k>\n{OPEN_RULES}endmodule\n",
        header(" <out> .List </out>")
    );
    let mutations = "[[mutation]]\nid = \"say-louder\"\nmisunderstanding = \"a test \
                     mutation\"\n  [[mutation.edit]]\n  rule = \"go\"\n  find = \"say(I)\"\n  \
                     replace = \"loud(I)\"\n";
    (flow.to_owned(), specification, mutations.to_owned())
}

/// The modules up to the main module's own sorts and rules, with `cells` after `<k>`.
fn header(cells: &str) -> String {
    format!(
        "module OPEN-SYNTAX\n  imports INT-SYNTAX\n  syntax Exp ::= Int | \"go\" \"(\" Int \
         \")\"\nendmodule\n\nmodule OPEN\n  imports OPEN-SYNTAX\n  imports INT\n  imports LIST\n  \
         imports MINT\n  imports BOOL\n  imports K-EQUAL\n  configuration <k> $PGM:Exp \
         </k>{cells}\n  syntax KResult ::= Int\n  syntax MInt{{8}}\n"
    )
}

/// The rows of one `run` of the flow `(flow, specification, mutations)` in a directory of its
/// own.
fn rows(name: &str, (flow, specification, mutations): (String, String, String)) -> Vec<Value> {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-open-points-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("programs")).unwrap();
    fs::write(dir.join("FLOW.toml"), flow).unwrap();
    fs::write(dir.join("MUTATIONS.toml"), mutations).unwrap();
    fs::write(dir.join("open.k"), specification).unwrap();
    fs::write(dir.join("programs/five.open"), "go(5)\n").unwrap();
    let rows = rows_in(&dir);
    let _ = fs::remove_dir_all(&dir);
    rows
}

fn rows_in(dir: &Path) -> Vec<Value> {
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let mutations = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
    let options = RunOptions {
        legacy_lock: None,
        only: Vec::new(),
        cache: None,
        compile_workers: None,
        memo: kink_flow::memo::MemoUse::On,
        schedule: kink_campaign::ScheduleMode::FirstKill,
        lock: None,
        locked: false,
    };
    let (document, _) = run(&manifest, &mutations, &options);
    assert_eq!(document["spec"]["outcome"], "admitted", "{document:#}");
    document["mutations"].as_array().unwrap().clone()
}

fn row<'r>(rows: &'r [Value], id: &str) -> &'r Value {
    rows.iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("no row {id}: {rows:#?}"))
}

/// The cause of the row's one executed entry, on the program `five`.
fn cause(row: &Value) -> &str {
    let executed = row["executed"].as_array().unwrap();
    assert_eq!(executed.len(), 1, "{row:#}");
    assert_eq!(executed[0]["program"], "five", "{row:#}");
    executed[0]["cause"].as_str().unwrap_or_default()
}

const STOPPED: &str = "1 leaf stopped at a step depending on mint-literal-out-of-range, taking \
                       no reading of it";

#[test]
fn a_mutant_whose_end_is_open_is_no_kill_and_its_cause_names_the_open_point() {
    let rows = rows("open", ends());
    let open = row(&rows, "to-open");
    assert_eq!(open["status"], "unknown", "{open:#}");
    assert_eq!(open["killer"], Value::Null, "{open:#}");
    assert!(cause(open).contains(STOPPED), "{open:#}");
}

#[test]
fn a_settled_end_beside_an_open_path_is_no_one_sided_kill() {
    let rows = rows("fork", ends());
    let fork = row(&rows, "to-fork");
    assert_eq!(fork["status"], "unknown", "{fork:#}");
    assert!(cause(fork).contains(STOPPED), "{fork:#}");
}

#[test]
fn a_difference_settled_before_the_open_point_still_kills() {
    let rows = rows("channel", channel());
    let louder = row(&rows, "say-louder");
    assert_eq!(louder["status"], "killed", "{louder:#}");
    assert_eq!(louder["killer"], "five", "{louder:#}");
    let slots = &louder["executed"][0]["slots"];
    assert_eq!(
        slots["observations"]["outcome"], "distinguish",
        "{louder:#}"
    );
    assert_eq!(
        slots["observations"]["position"],
        serde_json::json!({"at_end": false, "channel": "out", "index": 0}),
        "{louder:#}"
    );
    assert_eq!(
        slots["observations"]["sides"]["baseline"]["item"]["text"],
        "5"
    );
    assert_eq!(
        slots["observations"]["sides"]["mutant"]["item"]["text"],
        "6"
    );
    // The mutant's end is open: its end slots decide nothing.
    assert_eq!(slots["whole-term"]["outcome"], "unknown", "{louder:#}");
    assert_eq!(slots["exit-stop"]["outcome"], "unknown", "{louder:#}");
}
