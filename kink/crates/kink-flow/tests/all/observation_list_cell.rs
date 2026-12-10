//! An observation point whose cell holds a list. The record's element is the digest of the
//! cell's value, and the capture run that re-derives the baseline's side of a difference must
//! read that same value. kink decides `<out>(ListItem(5))` a value but not the bare
//! `ListItem(5)`, and the reader's element was read from the bare contents, so the capture run
//! found "undecided" where the record held a content, and the kill was an `error`
//! (`observation-capture`). The element is now the cell's value with the cell taken off.

use kink_flow::{
    FlowManifest, MutationList,
    search::{RunOptions, run},
};
use serde_json::{Value, json};
use std::{fs, path::PathBuf};

const FLOW: &str = "[spec]\nentry = \"o.k\"\nmain_module = \"O\"\nsyntax_module = \"O-SYNTAX\"\n\n\
                    [[observe.point]]\nname = \"said\"\nbefore = [\"O.keep\"]\nstutter = \
                    \"collapse\"\ncells = [\"out\"]\n\n[[program]]\nid = \"five\"\nfile = \
                    \"programs/five.o\"\n";

/// `go(5)` appends 5 to `<out>` and passes the point `said` before `keep`, with `<out>` holding
/// `ListItem(5)`. `say-louder` makes it append 6.
const SPECIFICATION: &str = "module O-SYNTAX\n  imports INT-SYNTAX\n  syntax Exp ::= Int | \"go\" \
                             \"(\" Int \")\"\nendmodule\n\nmodule O\n  imports O-SYNTAX\n  imports \
                             INT\n  imports LIST\n  configuration <k> $PGM:Exp </k> <out> .List \
                             </out>\n  syntax KResult ::= Int\n  syntax Exp ::= say(Int) | \
                             keep(Int)\n  rule [go]: <k> go(I:Int) => say(I) ...</k>\n  rule \
                             [say]: <k> say(I:Int) => keep(I) ...</k> <out> L => L ListItem(I) \
                             </out>\n  rule [keep]: <k> keep(I:Int) => I ...</k>\nendmodule\n";

const MUTATIONS: &str = "[[mutation]]\nid = \"say-louder\"\nmisunderstanding = \"a test \
                         mutation\"\n  [[mutation.edit]]\n  rule = \"go\"\n  find = \"say(I)\"\n  \
                         replace = \"say(I +Int 1)\"\n";

#[test]
fn a_point_on_a_list_cell_kills_with_both_sides_values() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "kink-flow-observation-list-cell-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("programs")).unwrap();
    fs::write(dir.join("FLOW.toml"), FLOW).unwrap();
    fs::write(dir.join("MUTATIONS.toml"), MUTATIONS).unwrap();
    fs::write(dir.join("o.k"), SPECIFICATION).unwrap();
    fs::write(dir.join("programs/five.o"), "go(5)\n").unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let mutations = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
    let options = RunOptions {
        programs: Vec::new(),
        programs_from: None,
        try_killers: Vec::new(),
        poll_floor: None,
        candidates: None,
        jobs: None,
        memory_reserve_kib: None,
        only: Vec::new(),
        cache: None,
        compile_workers: None,
        memo: kink_flow::memo::MemoUse::On,
        prune: None,
        schedule: kink_campaign::ScheduleMode::FirstKill,
        lock: None,
        locked: false,
        from: Vec::new(),
    };
    let (document, _) = run(&manifest, &mutations, &options);
    let _ = fs::remove_dir_all(&dir);
    let row = &document["mutations"][0];
    assert_eq!(row["status"], "killed", "{row:#}");
    assert_eq!(row["killer"], "five", "{row:#}");
    let difference = &row["executed"][0]["difference"];
    assert_eq!(
        difference["position"],
        json!({"at_end": false, "channel": "said", "index": 0}),
        "{row:#}"
    );
    let cell =
        |side: &str| -> Value { difference[side]["element"]["cells"]["out"]["text"].clone() };
    assert_eq!(cell("baseline"), "ListItem ( 5 )", "{row:#}");
    assert_eq!(cell("mutant"), "ListItem ( 6 )", "{row:#}");
}
