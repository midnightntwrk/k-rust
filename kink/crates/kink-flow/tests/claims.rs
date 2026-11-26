//! What a flow declares of an `[[implementation]]`'s verdicts (kc3, KC3-C; README "Waived
//! views and pairs"): `[[waiver]] check = "view"`, a difference from the definition the flow
//! waives (R20), and `agrees_with`, the claim that two implementations compute the
//! same function, their answers compared with each other (R21), on a K flow with kink-flow's own
//! front end.

use kink_flow::{
    CommandFiles, FlowCommand, FlowManifest, FrontEnd,
    cli::{EXIT_NO, EXIT_UNASKED, EXIT_YES, dispatch},
};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};

/// A definition with a finished end (`done`), a refused one with a reason (`failed`, `why`), and
/// a set cell (`<seen>`, which `add N ;` grows), so that a cell is compared up to its structure.
const CLAIMS_K: &str = r#"
module CLAIMS-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "add" Int ";" Stmt [symbol(add)]
                | "fail" Int [symbol(fail)]
endmodule

module CLAIMS
  imports CLAIMS-SYNTAX
  imports BASIC-K
  imports SET
  imports INT
  imports BOOL
  imports STRING
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> <seen> .Set </seen> </T>

  rule [run]: <k> print I ; => .K ... </k> <out> _ => I </out>
  rule [add]: <k> add I ; S => S ... </k> <seen> X => X SetItem(I) </seen>

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> _:OutCell _:SeenCell </T>) => true
  rule done(_) => false [owise]

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> fail _ </k> _:OutCell _:SeenCell </T>) => true
  rule failed(_) => false [owise]

  syntax String ::= why(TCell) [function, symbol(why)]
  rule why(<T> <k> fail I </k> _:OutCell _:SeenCell </T>) => "fail " +String Int2String(I)
endmodule
"#;

const HEAD: &str = "[spec]\nentry = \"claims.k\"\nmain_module = \"CLAIMS\"\nsyntax_module = \
                    \"CLAIMS-SYNTAX\"\n\n[[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
                    [[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \"why\"\n\n\
                    [[program]]\nid = \"print\"\ntext = \"print 3 ;\"\n\n[[program]]\nid = \
                    \"seen\"\ntext = \"add 1 ; add 2 ; print 5 ;\"\n\n[[program]]\nid = \
                    \"fail\"\ntext = \"fail 4\"\n\n";

/// The views every implementation here declares: whether it accepts, and the cells `<out>` and
/// `<seen>` of its end.
const VIEWS: &str = "{ name = \"accepts\", kind = \"accepts\", required = true }, { name = \
                     \"out\", compare = [\"out\", \"seen\"], required = true }";

/// A fresh directory for one test, under the target's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-claims-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("claims.k"), CLAIMS_K).unwrap();
    dir
}

/// One answer of an implementation, as its script prints it.
#[derive(Clone, Copy)]
struct Answers<'a> {
    print: &'a str,
    seen: &'a str,
    fail: &'a str,
}

/// The answers of an implementation that agrees with the definition everywhere.
const RIGHT: Answers<'static> = Answers {
    print: r#"{"end": "final", "cells": {"out": "3", "seen": ".Set"}}"#,
    seen: r#"{"end": "final", "cells": {"out": "5", "seen": "SetItem(1) SetItem(2)"}}"#,
    fail: r#"{"end": "rejected", "refused": {"end": "failed", "reason": "\"fail 4\""}}"#,
};

/// An implementation `name`, the script `<name>.sh` beside the flow
/// answering `answers` by the program's text, with `keys` after its views (a
/// `agrees_with`, or a top-level `[[waiver]]` naming it).
fn implementation(dir: &Path, name: &str, answers: Answers<'_>, keys: &str) -> String {
    let script = format!("{name}.sh");
    fs::write(
        dir.join(&script),
        format!(
            "req=$(cat)\ncase \"$req\" in\n  *'\"$text\":\"print 3 ;\"'*) printf '%s\\n' '{}' \
             ;;\n  *'\"$text\":\"add 1 ; add 2 ; print 5 ;\"'*) printf '%s\\n' '{}' ;;\n  *) \
             printf '%s\\n' '{}' ;;\nesac\n",
            answers.print, answers.seen, answers.fail
        ),
    )
    .unwrap();
    format!(
        "[[implementation]]\nname = \"{name}\"\ngiven = \
         \"inputs\"\ncommand = [\"sh\", \"{script}\"]\nviews = [{VIEWS}]\n{keys}\n"
    )
}

/// `kink-flow compare ARGS...` on `dir`'s flow, whose manifest is `HEAD` and `implementations`.
fn compare(dir: &Path, implementations: &str, args: &[&str]) -> (Value, u8) {
    fs::write(dir.join("FLOW.toml"), format!("{HEAD}{implementations}")).unwrap();
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse("compare", CommandFiles::default(), &args).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).expect("the command's thread does not panic")
}

/// Why the manifest of `HEAD` and `implementations` is refused: its error's text.
fn refused(dir: &Path, implementations: &str) -> String {
    fs::write(dir.join("FLOW.toml"), format!("{HEAD}{implementations}")).unwrap();
    FlowManifest::read(&dir.join("FLOW.toml"))
        .expect_err("the manifest is refused")
        .to_string()
}

/// The entry of `view` in the row of `implementation` on `program`.
#[track_caller]
fn entry<'d>(document: &'d Value, implementation: &str, program: &str, view: &str) -> &'d Value {
    document["rows"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["implementation"] == implementation && row["program"] == program)
        .and_then(|row| {
            row["views"]
                .as_array()?
                .iter()
                .find(|entry| entry["view"] == view)
        })
        .unwrap_or_else(|| panic!("{implementation} {program} {view}: {document:#}"))
}

/// The pair verdict of `program` under `view`, with its first difference and reason.
#[track_caller]
fn pair(document: &Value, program: &str, view: &str) -> Value {
    let pair = document["pairs"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|pair| pair["program"] == program && pair["view"] == view)
        .unwrap_or_else(|| panic!("{program} {view}: {document:#}"));
    json!([pair["verdict"], pair["difference"], pair["reason"]])
}

/// A function of the definition left in an answer's cell makes the cell different from the
/// definition's end and from another answer's, the difference naming the function and the leg:
/// nothing is evaluated, since an answer states a value (`1 +Int 2` is not the answer `3`).
#[test]
fn a_function_left_in_an_answer_makes_it_different() {
    let dir = scratch("unevaluated");
    let unevaluated = Answers {
        print: r#"{"end": "final", "cells": {"out": "1 +Int 2", "seen": ".Set"}}"#,
        ..RIGHT
    };
    let (document, status) = compare(
        &dir,
        &format!(
            "{}{}",
            implementation(&dir, "a", RIGHT, ""),
            implementation(&dir, "b", unevaluated, "agrees_with = \"a\"\n")
        ),
        &[],
    );
    assert_eq!(status, EXIT_NO, "{document:#}");
    let entry = entry(&document, "b", "print", "out");
    assert_eq!(entry["verdict"], "different", "{document:#}");
    assert_eq!(
        entry["difference"]["unevaluated"],
        "unevaluated `_+Int_` in the implementation's answer",
        "{document:#}"
    );
    let pair = pair(&document, "print", "out");
    assert_eq!(pair[0], "does-not-hold", "{document:#}");
    assert_eq!(
        pair[1]["unevaluated"],
        "unevaluated `_+Int_` in the `agrees_with` answer",
        "{document:#}"
    );
}

/// R20: a view waiver of the implementation (`[[waiver]] check = "view"`) makes the row's
/// `different` waived: the verdict and its first difference stay, the entry has `waiver`
/// (`{cites, reason, outcome: "waived"}`), and the required view decides status 0. The waiver is
/// a claim about that verdict: an `equal` there makes it `lapsed` (status 1, required or not),
/// and a verdict that is neither, a `not-compared` or a failed run, is `not-waived` with the
/// row's own status. A flow without a waiver gives the verdicts it gave.
#[test]
fn a_view_waiver_is_a_claim_about_one_verdict() {
    let dir = scratch("differences");
    const OFF: &str = "[[waiver]]\ncheck = \"view\"\nimplementation = \"off\"\nprogram = \
                       \"print\"\nview = \"out\"\ncites = \"KC3-C\"\nreason = \"it prints one more\"\n";
    let wrong = Answers {
        print: r#"{"end": "final", "cells": {"out": "4", "seen": ".Set"}}"#,
        ..RIGHT
    };
    // Without the waiver, the difference is a finding.
    let (plain, status) = compare(&dir, &implementation(&dir, "off", wrong, ""), &[]);
    assert_eq!(status, EXIT_NO, "{plain:#}");
    assert!(plain.get("waivers").is_none(), "{plain:#}");
    assert!(plain["summary"].get("waivers").is_none(), "{plain:#}");
    assert!(entry(&plain, "off", "print", "out").get("waiver").is_none());

    let (document, status) = compare(&dir, &implementation(&dir, "off", wrong, OFF), &[]);
    assert_eq!(status, EXIT_YES, "{document:#}");
    let off = entry(&document, "off", "print", "out");
    assert_eq!(off["verdict"], "different", "{document:#}");
    assert_eq!(
        off["difference"],
        plain["rows"][0]["views"][1]["difference"]
    );
    assert_eq!(
        off["waiver"],
        json!({"cites": "KC3-C", "reason": "it prints one more", "ticket": null,
               "outcome": "waived"})
    );
    assert_eq!(
        document["waivers"],
        json!([{"check": "view", "implementation": "off", "program": "print", "view": "out",
                "cites": "KC3-C", "reason": "it prints one more", "ticket": null,
                "outcome": "waived", "verdict": "different"}])
    );
    assert_eq!(
        document["summary"]["waivers"],
        json!({"waived": 1, "lapsed": 0, "not-waived": 0})
    );
    let text = kink_flow::compare::text(&document).unwrap();
    assert!(
        text.contains("off print out (required): different (waived); waiver: it prints one more\n"),
        "{text}"
    );
    assert!(
        text.contains("; waivers: 1 waived, 0 lapsed, 0 not-waived;"),
        "{text}"
    );

    // The implementation now agrees: the waiver outlives its difference, even on a view that is
    // not required.
    let reported = implementation(&dir, "off", RIGHT, OFF).replace(
        "compare = [\"out\", \"seen\"], required = true",
        "compare = [\"out\", \"seen\"]",
    );
    let (gone, status) = compare(&dir, &reported, &[]);
    assert_eq!(status, EXIT_NO, "{gone:#}");
    assert_eq!(
        entry(&gone, "off", "print", "out")["waiver"]["outcome"],
        "lapsed"
    );
    assert_eq!(gone["waivers"][0]["verdict"], "equal", "{gone:#}");

    // The run fails: no verdict, and the row's own status (a required view without one).
    let crash = Answers {
        print: "not json",
        ..RIGHT
    };
    let (failed, status) = compare(&dir, &implementation(&dir, "off", crash, OFF), &[]);
    assert_eq!(status, EXIT_UNASKED, "{failed:#}");
    assert_eq!(
        json!([
            failed["waivers"][0]["outcome"],
            failed["waivers"][0]["verdict"]
        ]),
        json!(["not-waived", null]),
        "{failed:#}"
    );
    let text = kink_flow::compare::text(&failed).unwrap();
    assert!(
        text.contains("off print out: waiver not-waived (no verdict): it prints one more\n"),
        "{text}"
    );

    // A comparison of nothing is `not-compared` (status 2), which the waiver leaves as it is.
    let empty = Answers {
        print: r#"{"end": "final", "cells": {}}"#,
        ..RIGHT
    };
    let inline = implementation(&dir, "off", empty, OFF).replace(
        "compare = [\"out\", \"seen\"], required = true",
        "required = true",
    );
    let (nothing, status) = compare(&dir, &inline, &[]);
    assert_eq!(status, EXIT_UNASKED, "{nothing:#}");
    let entry = entry(&nothing, "off", "print", "out");
    assert_eq!(
        json!([
            entry["verdict"],
            entry["reason"],
            entry["waiver"]["outcome"]
        ]),
        json!(["not-compared", "compared-nothing", "not-waived"]),
        "{nothing:#}"
    );
}

/// R20: a view waiver naming no implementation, no program of the flow or no view of its
/// implementation, and a second waiver of one (implementation, program, view), refuse the
/// manifest, naming the waiver.
#[test]
fn a_view_waiver_names_a_program_and_a_view_once() {
    let dir = scratch("difference-errors");
    let entry = |implementation: &str, program: &str, view: &str| {
        format!(
            "[[waiver]]\ncheck = \"view\"\nimplementation = \"{implementation}\"\nprogram = \
             \"{program}\"\nview = \"{view}\"\ncites = \"c\"\nreason = \"r\"\n"
        )
    };
    for (keys, expected) in [
        (
            entry("y", "print", "out"),
            "waiver[0].implementation: `y` is no implementation of the flow",
        ),
        (
            entry("x", "missing", "out"),
            "waiver[0].program: `missing` is no program of the flow",
        ),
        (
            entry("x", "print", "cells"),
            "waiver[0].view: `cells` is no view of the implementation `x`",
        ),
        (
            format!(
                "{}{}",
                entry("x", "print", "out"),
                entry("x", "print", "out")
            ),
            "waiver[1]: the verdict of `x` on `print` under `out` is waived twice",
        ),
    ] {
        let error = refused(&dir, &implementation(&dir, "x", RIGHT, &keys));
        assert!(error.starts_with(expected), "{error}");
    }
}

/// R21: `agrees_with` compares two implementations' answers with each other under every view
/// both declare, by the comparisons that compare an answer with the definition: whether each
/// accepts, the refusals' parts both state (reasons as terms), the end's word and its cells (K
/// terms, by k-rust's canonical form: up to the unit, associativity and commutativity of a set).
/// The verdict does not depend on which side declares the claim, and a pair declared on both
/// sides is one pair.
#[test]
fn a_pair_compares_two_answers_as_an_answer_is_compared_with_the_definition() {
    let dir = scratch("pairs");
    let respelled = Answers {
        print: r#"{"end": "final", "cells": {"out": "3", "seen": ".Set .Set"}}"#,
        seen: r#"{"end": "final", "cells": {"out": "5", "seen": "SetItem(2) SetItem(1)"}}"#,
        fail: r#"{"end": "rejected", "refused": {"end": "failed", "reason": "\"fail 4\""}}"#,
    };
    let flows = [
        format!(
            "{}{}",
            implementation(&dir, "a", RIGHT, ""),
            implementation(&dir, "b", respelled, "agrees_with = \"a\"\n")
        ),
        format!(
            "{}{}",
            implementation(&dir, "a", RIGHT, "agrees_with = \"b\"\n"),
            implementation(&dir, "b", respelled, "")
        ),
        format!(
            "{}{}",
            implementation(&dir, "a", RIGHT, "agrees_with = \"b\"\n"),
            implementation(&dir, "b", respelled, "agrees_with = \"a\"\n")
        ),
    ];
    for flow in &flows {
        let (document, status) = compare(&dir, flow, &[]);
        assert_eq!(status, EXIT_YES, "{document:#}");
        let pairs = document["pairs"].as_array().unwrap();
        assert_eq!(pairs.len(), 6, "{document:#}");
        for pair in pairs {
            assert_eq!(
                json!([
                    pair["implementation"],
                    pair["agrees_with"],
                    pair["verdict"],
                    pair["status"],
                    pair["definition"][0]
                ]),
                json!(["a", "b", "holds", 0, "equal"]),
                "{document:#}"
            );
        }
        assert_eq!(
            document["summary"]["pairs"],
            json!({"holds": 6, "does-not-hold": 0, "both-differ-from-definition": 0,
                   "not-compared": 0}),
            "{document:#}"
        );
    }
    // Declared the other way round, `b` is the pair's first: the same verdicts.
    let (document, _) = compare(
        &dir,
        &format!(
            "{}{}",
            implementation(&dir, "b", respelled, "agrees_with = \"a\"\n"),
            implementation(&dir, "a", RIGHT, "")
        ),
        &[],
    );
    let verdicts = document["pairs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| json!([pair["implementation"], pair["agrees_with"], pair["verdict"]]))
        .collect::<Vec<_>>();
    assert_eq!(
        verdicts,
        vec![json!(["b", "a", "holds"]); 6],
        "{document:#}"
    );

    // Each part that differs is the first difference, named by the pair's two sides.
    let other = Answers {
        print: r#"{"end": "final", "cells": {"out": "4", "seen": ".Set"}}"#,
        seen: r#"{"end": "final", "cells": {"out": "5", "seen": "SetItem(1)"}}"#,
        fail: r#"{"end": "rejected", "refused": {"end": "failed", "reason": "\"fail 5\""}}"#,
    };
    let (document, status) = compare(
        &dir,
        &format!(
            "{}{}",
            implementation(&dir, "a", RIGHT, ""),
            implementation(&dir, "c", other, "agrees_with = \"a\"\n")
        ),
        &[],
    );
    assert_eq!(status, EXIT_NO, "{document:#}");
    let cell = |cell: &str, first: &str, second: &str| {
        json!({"format": "kink-pair/1", "at": "cell", "cell": cell, "implementation": first,
               "agrees_with": second})
    };
    assert_eq!(
        pair(&document, "print", "out"),
        json!(["does-not-hold", cell("out", "3", "4"), null]),
        "{document:#}"
    );
    assert_eq!(
        pair(&document, "seen", "out"),
        json!([
            "does-not-hold",
            cell("seen", "SetItem(1) SetItem(2)", "SetItem(1)"),
            null
        ])
    );
    assert_eq!(
        pair(&document, "fail", "accepts"),
        json!(["does-not-hold", {"format": "kink-pair/1", "at": "refused",
                            "implementation": {"end": "failed", "reason": "\"fail 4\""},
                            "agrees_with": {"end": "failed", "reason": "\"fail 5\""}}, null])
    );
    assert_eq!(pair(&document, "print", "accepts")[0], "holds");
    let pair_status = document["pairs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|pair| pair["verdict"] == "does-not-hold")
        .unwrap()["status"]
        .clone();
    assert_eq!(pair_status, 1);
    let text = kink_flow::compare::text(&document).unwrap();
    assert!(
        text.contains("a ~ c print out: does-not-hold at cell `out`: a 3, c 4\n"),
        "{text}"
    );
    assert!(text.contains("a ~ c print accepts: holds\n"), "{text}");
    assert!(
        text.contains(
            "; pairs: 2 holds, 4 does-not-hold, 0 both-differ-from-definition, 0 not-compared;"
        ),
        "{text}"
    );

    // One accepts where the other rejects.
    let rejects = Answers {
        print: RIGHT.fail,
        ..RIGHT
    };
    let (document, _) = compare(
        &dir,
        &format!(
            "{}{}",
            implementation(&dir, "a", RIGHT, ""),
            implementation(&dir, "d", rejects, "agrees_with = \"a\"\n")
        ),
        &[],
    );
    assert_eq!(
        pair(&document, "print", "accepts"),
        json!(["does-not-hold", {"format": "kink-pair/1", "at": "accepts", "implementation": "accepts",
                            "agrees_with": "rejects"}, null]),
        "{document:#}"
    );
}

/// R21: a pair one side of which gave no answer is `not-compared` (status 0: the row carries the
/// failure), and a pair that agrees where both differ from the definition is
/// `both-differ-from-definition`, the finding of the claim's fixed point.
#[test]
fn a_pair_with_no_answer_or_against_the_definition() {
    let dir = scratch("pair-sides");
    let crash = Answers {
        print: "not json",
        ..RIGHT
    };
    let (document, status) = compare(
        &dir,
        &format!(
            "{}{}",
            implementation(&dir, "a", RIGHT, ""),
            implementation(&dir, "e", crash, "agrees_with = \"a\"\n")
        ),
        &[],
    );
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    let verdict = pair(&document, "print", "out");
    assert_eq!(
        json!([verdict[0], verdict[2]]),
        json!(["not-compared", "no-answer"]),
        "{document:#}"
    );
    assert_eq!(pair(&document, "seen", "out")[0], "holds");

    let both = Answers {
        print: r#"{"end": "final", "cells": {"out": "7", "seen": ".Set"}}"#,
        ..RIGHT
    };
    let (document, status) = compare(
        &dir,
        &format!(
            "{}{}",
            implementation(&dir, "f", both, ""),
            implementation(&dir, "g", both, "agrees_with = \"f\"\n")
        ),
        &[],
    );
    assert_eq!(status, EXIT_NO, "{document:#}");
    assert_eq!(
        pair(&document, "print", "out"),
        json!(["both-differ-from-definition", null, null]),
        "{document:#}"
    );
    assert_eq!(
        document["summary"]["pairs"]["both-differ-from-definition"], 1,
        "{document:#}"
    );
    // `--only` one side compares no pair.
    let (only, _) = compare(
        &dir,
        &format!(
            "{}{}",
            implementation(&dir, "f", both, ""),
            implementation(&dir, "g", both, "agrees_with = \"f\"\n")
        ),
        &["--only", "g"],
    );
    assert!(only.get("pairs").is_none(), "{only:#}");
}

/// R21: `agrees_with` naming the implementation itself or no implementation of the flow, or one
/// it shares no view a pair is compared under with, or whose view of one name is declared
/// otherwise, refuses the manifest.
#[test]
fn a_pair_names_another_implementation_of_the_flow() {
    let dir = scratch("pair-errors");
    for (flow, expected) in [
        (
            implementation(&dir, "a", RIGHT, "agrees_with = \"a\"\n"),
            "implementation[0].agrees_with: `a` is this implementation",
        ),
        (
            implementation(&dir, "a", RIGHT, "agrees_with = \"z\"\n"),
            "implementation[0].agrees_with: `z` is no implementation of the flow",
        ),
        (
            format!(
                "{}{}",
                implementation(&dir, "a", RIGHT, ""),
                implementation(&dir, "b", RIGHT, "agrees_with = \"a\"\n").replace(
                    "name = \"out\", compare = [\"out\", \"seen\"]",
                    "name = \"out\", compare = [\"out\"]"
                )
            ),
            "implementation[1].agrees_with: the view `out` of `b` and of `a` are declared otherwise",
        ),
        (
            format!(
                "{}{}",
                implementation(&dir, "a", RIGHT, ""),
                implementation(&dir, "b", RIGHT, "agrees_with = \"a\"\n")
                    .replace("name = \"accepts\"", "name = \"takes\"")
                    .replace("name = \"out\"", "name = \"cells\"")
            ),
            "implementation[1].agrees_with: `b` and `a` share no view",
        ),
    ] {
        let error = refused(&dir, &flow);
        assert!(error.starts_with(expected), "{error}");
    }
}

/// R21: the lock's `[compare]` section holds each pair verdict (`[[compare.pair]]`), and
/// `--locked` checks them: a pair that moves while no row against the definition does is
/// `stale`, also under `--only` naming both sides. A pair one side of which gave no answer keeps
/// its recorded row. A section without a pair has no pair row.
#[test]
fn a_lock_records_and_checks_the_pairs() {
    let dir = scratch("pair-lock");
    let lock = dir.join("kink.lock");
    let lock_arg = lock.to_str().unwrap().to_owned();
    // Both differ from the definition at `<out>`, the first cell compared.
    let wrong = Answers {
        print: r#"{"end": "final", "cells": {"out": "4", "seen": ".Set"}}"#,
        ..RIGHT
    };
    let flow = |answers: Answers<'_>| {
        format!(
            "{}{}",
            implementation(&dir, "a", wrong, ""),
            implementation(&dir, "b", answers, "agrees_with = \"a\"\n")
        )
    };
    let (written, _) = compare(&dir, &flow(wrong), &["--lock", &lock_arg]);
    assert_eq!(written["lock"]["status"], "created", "{written:#}");
    let section = fs::read_to_string(&lock).unwrap();
    for pair in [
        "[[compare.pair]]\nimplementation = \"a\"\nagrees_with = \"b\"\nprogram = \"print\"\nview \
         = \"accepts\"\nverdict = \"holds\"\n",
        "program = \"print\"\nview = \"out\"\nverdict = \"both-differ-from-definition\"\n",
    ] {
        assert!(section.contains(pair), "{section}\n{:#}", written["pairs"]);
    }
    let (locked, _) = compare(&dir, &flow(wrong), &["--lock", &lock_arg, "--locked"]);
    assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");

    // `b` now differs at `<seen>` too: its row's first difference is still `<out>`'s, so no row
    // moves, and the pair does.
    let worse = Answers {
        print: r#"{"end": "final", "cells": {"out": "4", "seen": "SetItem(9)"}}"#,
        ..RIGHT
    };
    for args in [
        vec!["--lock", &lock_arg, "--locked"],
        vec![
            "--lock", &lock_arg, "--locked", "--only", "a", "--only", "b",
        ],
    ] {
        let (stale, status) = compare(&dir, &flow(worse), &args);
        assert_eq!(status, EXIT_NO, "{stale:#}");
        assert_eq!(stale["lock"]["status"], "stale", "{args:?}: {stale:#}");
        assert_eq!(stale["lock"]["changes"], json!([]), "{args:?}: {stale:#}");
        assert_eq!(
            stale["lock"]["pair_changes"],
            json!([{"implementation": "a", "agrees_with": "b", "program": "print", "view": "out",
                    "recorded": {"verdict": "both-differ-from-definition", "reason": null,
                                 "difference": null},
                    "now": {"verdict": "does-not-hold", "reason": null,
                            "difference": stale["lock"]["pair_changes"][0]["now"]["difference"]}}]),
            "{args:?}: {stale:#}"
        );
        let lines = kink_flow::lock::stale_lines(&stale);
        assert!(
            lines.iter().any(|line| line.ends_with(
                "a ~ b print out: pair recorded both-differ-from-definition, now does-not-hold \
                 {\"agrees_with\":\"SetItem(9)\",\"at\":\"cell\",\"cell\":\"seen\",\"format\":\
                 \"kink-pair/1\",\"implementation\":\".Set\"}"
            )),
            "{args:?}: {lines:#?}"
        );
    }
    let (rewritten, _) = compare(&dir, &flow(worse), &["--lock", &lock_arg]);
    assert_eq!(rewritten["lock"]["status"], "written", "{rewritten:#}");
    let section = fs::read_to_string(&lock).unwrap();
    assert!(
        section.contains(
            "program = \"print\"\nview = \"out\"\nverdict = \"does-not-hold\"\ndifference = \
             '{\"agrees_with\":\"SetItem(9)\",\"at\":\"cell\",\"cell\":\"seen\",\"format\":\
             \"kink-pair/1\",\"implementation\":\".Set\"}'\n"
        ),
        "{section}"
    );

    // `b` fails on `print`: its pairs there keep their recorded rows, byte for byte.
    let crash = Answers {
        print: "not json",
        ..RIGHT
    };
    let recorded = fs::read(&lock).unwrap();
    let (kept, _) = compare(&dir, &flow(crash), &["--lock", &lock_arg]);
    assert_eq!(
        fs::read_to_string(&lock).unwrap(),
        String::from_utf8(recorded).unwrap(),
        "{kept:#}"
    );
    let (undecided, _) = compare(&dir, &flow(crash), &["--lock", &lock_arg, "--locked"]);
    assert_eq!(undecided["lock"]["status"], "undecided", "{undecided:#}");

    // No pair, no pair row.
    let _ = compare(
        &dir,
        &implementation(&dir, "a", RIGHT, ""),
        &["--lock", &lock_arg],
    );
    let section = fs::read_to_string(&lock).unwrap();
    assert!(!section.contains("compare.pair"), "{section}");
}

/// `compare ARGS...` on `dir`'s flow of `head` and `implementations`.
fn compare_flow(dir: &Path, head: &str, implementations: &str, args: &[&str]) -> (Value, u8) {
    fs::write(dir.join("FLOW.toml"), format!("{head}{implementations}")).unwrap();
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse("compare", CommandFiles::default(), &args).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).expect("the command's thread does not panic")
}

/// `compare` on `dir`'s flow whose `[budget]` cuts the definition's run of `seen` (three steps)
/// after its first, under an `[observe]` point the first passes: the definition has no end
/// there, only a prefix (`comparable-prefix`), and no implementation here has a trace view.
fn compare_cut(dir: &Path, implementations: &str) -> (Value, u8) {
    let head = format!(
        "{HEAD}[budget]\nmax_depth = 1\n\n[[observe.point]]\nname = \"added\"\nbefore = \
         [\"CLAIMS.add\"]\nstutter = \"collapse\"\ncells = [\"seen\"]\n\n"
    );
    compare_flow(dir, &head, implementations, &[])
}

/// `dir`'s definition with two more programs the definition gives no end: `pow -1 ;`, a power at
/// a negative exponent, at which a strict run stops (the open point `int-pow-negative`), and
/// `spin ;`, which never ends, so the clock (500 ms, the work budget too large to bind first)
/// stops it on every host. Each implementation here answers both as it answers `fail 4`; its own
/// clock is the default's.
fn no_end_head(dir: &Path) -> String {
    let k = CLAIMS_K
        .replace(
            "| \"fail\" Int [symbol(fail)]",
            "| \"fail\" Int [symbol(fail)]\n                | \"pow\" Int \";\" \
             [symbol(pow)]\n                | \"spin\" \";\" [symbol(spin)]",
        )
        .replace(
            "  rule [add]:",
            "  rule [pow]: <k> pow I ; => .K ... </k> <out> _ => 2 ^Int I </out>\n  rule [spin]: \
             <k> spin ; => spin ; ... </k>\n  rule [add]:",
        );
    fs::write(dir.join("claims.k"), k).unwrap();
    format!(
        "{HEAD}[[program]]\nid = \"pow\"\ntext = \"pow -1 ;\"\n\n[[program]]\nid = \
         \"spin\"\ntext = \"spin ;\"\n\n[budget]\ntime_ms = 500\nmax_depth = 1000000000\n\
         work_factor = 1000000000000\n\n"
    )
}

/// The class of the definition's run of `program` in `document`.
fn class<'d>(document: &'d Value, program: &str) -> &'d Value {
    &document["programs"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["id"] == program)
        .unwrap_or_else(|| panic!("{program}: {document:#}"))["class"]
}

/// The row of `implementation` on `program`.
#[track_caller]
fn row<'d>(document: &'d Value, implementation: &str, program: &str) -> &'d Value {
    document["rows"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["implementation"] == implementation && row["program"] == program)
        .unwrap_or_else(|| panic!("{implementation} {program}: {document:#}"))
}

/// Every pair verdict of `program` under `view`, as `[implementation, agrees_with, verdict]`, in
/// the document's order.
fn pairs_of(document: &Value, program: &str, view: &str) -> Value {
    document["pairs"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .filter(|pair| pair["program"] == program && pair["view"] == view)
        .map(|pair| json!([pair["implementation"], pair["agrees_with"], pair["verdict"]]))
        .collect()
}

/// M2a: `agrees_with` names several implementations as an array, so the pairs of N
/// implementations each compared with each other are declared; a pair declared from both sides is
/// one pair. A declaration of one name keeps the string it had in the document.
///
/// A pair reads no side of the definition, so it is compared where the definition's run has no
/// end (here cut by `[budget]`): each implementation in a pair is asked there, its view rows stay
/// the definition's `not-compared` as they were, and its answer is the pair's side. An
/// implementation in no pair is not asked there, as before.
#[test]
fn pairs_of_several_implementations_are_compared_where_the_definition_has_no_end() {
    let dir = scratch("pair-matrix");
    let other = Answers {
        seen: r#"{"end": "final", "cells": {"out": "6", "seen": "SetItem(1) SetItem(2)"}}"#,
        ..RIGHT
    };
    let flow = format!(
        "{}{}{}{}",
        implementation(&dir, "a", RIGHT, "agrees_with = [\"b\", \"c\"]\n"),
        implementation(&dir, "b", RIGHT, "agrees_with = [\"c\", \"a\"]\n"),
        implementation(&dir, "c", other, ""),
        implementation(&dir, "lone", RIGHT, ""),
    );
    let (document, _) = compare_cut(&dir, &flow);
    assert_eq!(
        class(&document, "seen"),
        "comparable-prefix",
        "{document:#}"
    );
    // The definition has no end on `seen`: every row's view says so, as the row of `lone`, in no
    // pair, does.
    let unpaired = entry(&document, "lone", "seen", "out");
    assert_eq!(unpaired["verdict"], "not-compared", "{document:#}");
    for name in ["a", "b", "c"] {
        let out = entry(&document, name, "seen", "out");
        assert_eq!(
            json!([out["verdict"], out["reason"], out["detail"]]),
            json!([unpaired["verdict"], unpaired["reason"], unpaired["detail"]]),
            "{document:#}"
        );
    }
    assert!(
        row(&document, "a", "seen")["answer"].is_object(),
        "{document:#}"
    );
    assert!(
        row(&document, "c", "seen")["answer"].is_object(),
        "{document:#}"
    );
    assert!(
        row(&document, "lone", "seen")["answer"].is_null(),
        "{document:#}"
    );
    assert!(
        row(&document, "lone", "seen")["request_sha256"].is_null(),
        "{document:#}"
    );
    // Three pairs, each once, compared on `seen` by the answers alone.
    assert_eq!(
        pairs_of(&document, "seen", "out"),
        json!([
            ["a", "b", "holds"],
            ["a", "c", "does-not-hold"],
            ["b", "c", "does-not-hold"]
        ]),
        "{document:#}"
    );
    assert_eq!(
        pairs_of(&document, "seen", "accepts"),
        json!([
            ["a", "b", "holds"],
            ["a", "c", "holds"],
            ["b", "c", "holds"]
        ]),
        "{document:#}"
    );
    assert_eq!(
        document["implementations"][0]["agrees_with"],
        json!(["b", "c"])
    );
    let (one, _) = compare(
        &dir,
        &format!(
            "{}{}",
            implementation(&dir, "a", RIGHT, "agrees_with = \"b\"\n"),
            implementation(&dir, "b", RIGHT, "")
        ),
        &[],
    );
    assert_eq!(one["implementations"][0]["agrees_with"], json!("b"));
}

/// M2a: where the definition has no end, a pair one of whose sides spends its own budget
/// (`exhausted`) is `not-compared` (`no-answer`), never `agree`, and so is a pair both of whose
/// sides do.
#[test]
fn a_pair_with_an_exhausted_side_is_not_compared_where_the_definition_has_no_end() {
    let dir = scratch("pair-exhausted");
    let exhausted = Answers {
        seen: r#"{"end": "exhausted", "reason": "out of fuel"}"#,
        ..RIGHT
    };
    for (first, second) in [(RIGHT, exhausted), (exhausted, exhausted)] {
        let flow = format!(
            "{}{}",
            implementation(&dir, "a", first, "agrees_with = [\"b\"]\n"),
            implementation(&dir, "b", second, "")
        );
        let (document, _) = compare_cut(&dir, &flow);
        for view in ["accepts", "out"] {
            assert_eq!(
                pair(&document, "seen", view),
                json!(["not-compared", null, "no-answer"]),
                "{document:#}"
            );
        }
        assert_eq!(
            row(&document, "b", "seen")["failure"]["kind"],
            "exhausted",
            "{document:#}"
        );
        assert_eq!(
            entry(&document, "b", "seen", "out")["verdict"],
            "not-compared",
            "{document:#}"
        );
    }
}

/// M2a: an array `agrees_with` names each implementation once, each another implementation of
/// the flow, and at least one; each mistake refuses the manifest at the item.
#[test]
fn an_agrees_with_array_names_other_implementations_once() {
    let dir = scratch("pair-array-errors");
    let b = implementation(&dir, "b", RIGHT, "");
    for (keys, expected) in [
        (
            "agrees_with = []\n",
            "implementation[0].agrees_with: names no implementation",
        ),
        (
            "agrees_with = [\"b\", \"b\"]\n",
            "implementation[0].agrees_with[1]: `b` is named twice",
        ),
        (
            "agrees_with = [\"b\", \"a\"]\n",
            "implementation[0].agrees_with[1]: `a` is this implementation",
        ),
        (
            "agrees_with = [\"b\", \"z\"]\n",
            "implementation[0].agrees_with[1]: `z` is no implementation of the flow",
        ),
        (
            "agrees_with = [\"b\", 3]\n",
            "implementation[0].agrees_with[1]: expected a string",
        ),
    ] {
        let flow = format!("{}{b}", implementation(&dir, "a", RIGHT, keys));
        let error = refused(&dir, &flow);
        assert!(error.starts_with(expected), "{error}");
    }
}

/// M2a: a pair is compared where a strict run of the definition stops at an open point (`unknown`)
/// and where the clock stops it (`timeout`), as where its bounds cut it. In the lock, a pair whose
/// definition run the clock stopped keeps its recorded row, as that run's rows do, but where it
/// now disagrees, which no host's definition run changes; a run asked only for a pair that fails
/// gave the pair no answer, and keeps its record.
#[test]
fn a_pair_is_compared_where_a_strict_run_stops_or_the_clock_does() {
    let dir = scratch("pair-no-end");
    let lock = dir.join("kink.lock");
    let lock_arg = lock.to_str().unwrap().to_owned();
    let head = no_end_head(&dir);
    let flow = |answers: Answers<'_>| {
        format!(
            "{}{}{}",
            implementation(&dir, "a", RIGHT, "agrees_with = [\"b\"]\ntime_ms = 60000\n"),
            implementation(&dir, "b", answers, "time_ms = 60000\n"),
            implementation(&dir, "lone", RIGHT, "time_ms = 60000\n"),
        )
    };
    let (document, _) = compare_flow(&dir, &head, &flow(RIGHT), &["--lock", &lock_arg]);
    assert_eq!(
        json!([class(&document, "pow"), class(&document, "spin")]),
        json!(["unknown", "timeout"]),
        "{document:#}"
    );
    for program in ["pow", "spin"] {
        for name in ["a", "b"] {
            assert!(
                row(&document, name, program)["answer"].is_object(),
                "{document:#}"
            );
            assert_eq!(
                entry(&document, name, program, "out")["reason"],
                "definition",
                "{document:#}"
            );
        }
        assert!(
            row(&document, "lone", program)["answer"].is_null(),
            "{document:#}"
        );
        for view in ["accepts", "out"] {
            assert_eq!(
                pairs_of(&document, program, view),
                json!([["a", "b", "holds"]]),
                "{document:#}"
            );
        }
    }
    assert_eq!(row(&document, "a", "spin")["clock_stopped"], "baseline");
    let section = fs::read_to_string(&lock).unwrap();
    assert!(
        section.contains("program = \"spin\"\nview = \"accepts\"\nverdict = \"holds\"\n"),
        "{section}"
    );

    // `b` fails wherever it answers as on `fail 4`: no pair has its answer, and the lock keeps
    // every recorded pair row.
    let broken = Answers {
        fail: "not json",
        ..RIGHT
    };
    let (failed, _) = compare_flow(
        &dir,
        &head,
        &flow(broken),
        &["--lock", &lock_arg, "--locked"],
    );
    assert_eq!(row(&failed, "b", "pow")["failure"]["kind"], "malformed");
    assert_eq!(
        pair(&failed, "pow", "accepts"),
        json!(["not-compared", null, "no-answer"]),
        "{failed:#}"
    );
    // Not confirmed either: the failed run decided nothing, so no recorded row moves.
    assert_eq!(failed["lock"]["status"], "undecided", "{failed:#}");
    assert_eq!(failed["lock"]["changes"], json!([]), "{failed:#}");
    assert!(
        failed["lock"]["pair_changes"]
            .as_array()
            .is_none_or(Vec::is_empty),
        "{failed:#}"
    );

    // `b` now ends where `a` rejects: on `spin`, whose definition run the clock stopped, the
    // pair's `disagree` replaces the record.
    let ends = Answers {
        fail: r#"{"end": "final", "cells": {"out": "0", "seen": ".Set"}}"#,
        ..RIGHT
    };
    let (moved, status) =
        compare_flow(&dir, &head, &flow(ends), &["--lock", &lock_arg, "--locked"]);
    assert_eq!(status, EXIT_NO, "{moved:#}");
    assert_eq!(moved["lock"]["status"], "stale", "{moved:#}");
    let changed = moved["lock"]["pair_changes"]
        .as_array()
        .unwrap_or_else(|| panic!("{moved:#}"))
        .iter()
        .filter(|change| change["program"] == "spin" && change["view"] == "accepts")
        .map(|change| json!([change["recorded"]["verdict"], change["now"]["verdict"]]))
        .collect::<Vec<_>>();
    assert_eq!(
        changed,
        vec![json!(["holds", "does-not-hold"])],
        "{moved:#}"
    );
}
