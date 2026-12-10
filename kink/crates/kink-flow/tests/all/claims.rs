//! What a flow declares of its subjects' verdicts (kc3, KC3-C; README "Waived views", "Checks
//! between subjects"): `[[waiver]] check = "view"`, a difference from the definition the flow
//! waives (R20), and `[[check]]`, the claim that the specification and implementations give one
//! value of a projection, each program's subjects partitioned by the values they give (landing
//! 7b), on a K flow with kink-flow's own front end.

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
    print: r#"{"end": "final", "readings": [], "cells": {"out": "3", "seen": ".Set"}}"#,
    seen: r#"{"end": "final", "readings": [], "cells": {"out": "5", "seen": "SetItem(1) SetItem(2)"}}"#,
    fail: r#"{"end": "rejected", "readings": [], "refused": {"end": "failed", "reason": "\"fail 4\""}}"#,
};

/// An implementation `name`, the script `<name>.sh` beside the flow
/// answering `answers` by the program's text, with `keys` after its views (another key of
/// the implementation, or a top-level `[[waiver]]` naming it).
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
        print: r#"{"end": "final", "readings": [], "cells": {"out": "4", "seen": ".Set"}}"#,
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
        print: r#"{"end": "final", "readings": [], "cells": {}}"#,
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

/// The projections the checks here compare under: `out`, the cells `<out>` and `<seen>` of an
/// end, and `accepts`, whether a subject accepts the program.
const PROJECTIONS: &str = "[[projection]]\nname = \"out\"\ncompare = [\"out\", \"seen\"]\n\n\
                           [[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n\n";

/// A subject `name` of the checks here: the script `<name>.sh`, answering `answers` by the
/// program's text, with views of both projections (not required: the checks decide the status),
/// and `keys` after them.
fn subject(dir: &Path, name: &str, answers: Answers<'_>, keys: &str) -> String {
    implementation(dir, name, answers, keys).replace(
        &format!("views = [{VIEWS}]"),
        "views = [{ projection = \"accepts\" }, { projection = \"out\" }]",
    )
}

/// A `[[check]]` `name` over `subjects` (as written) under `projection`, with `keys` after them.
fn check(name: &str, projection: &str, subjects: &str, keys: &str) -> String {
    format!(
        "[[check]]\nname = \"{name}\"\nprojection = \"{projection}\"\nsubjects = {subjects}\n\
         {keys}\n"
    )
}

/// `compare ARGS...` on `dir`'s flow of `HEAD`, the projections and `declarations`.
fn checked(dir: &Path, declarations: &str, args: &[&str]) -> (Value, u8) {
    compare_flow(dir, &format!("{HEAD}{PROJECTIONS}"), declarations, args)
}

/// The row of the check `name` on `program`: `[verdict, classes (each class's subjects), beside
/// (each `[subject, reason]`), reason, status]`.
#[track_caller]
fn check_row(document: &Value, name: &str, program: &str) -> Value {
    let row = document["checks"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["check"] == name && row["program"] == program)
        .unwrap_or_else(|| panic!("{name} {program}: {document:#}"));
    json!([
        row["verdict"],
        row["classes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|class| class["subjects"].clone())
            .collect::<Vec<_>>(),
        row["beside"]
            .as_array()
            .unwrap()
            .iter()
            .map(|beside| json!([beside["subject"], beside["reason"]]))
            .collect::<Vec<_>>(),
        row["reason"],
        row["status"],
    ])
}

/// The full row of the check `name` on `program`.
#[track_caller]
fn full_row<'d>(document: &'d Value, name: &str, program: &str) -> &'d Value {
    document["checks"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["check"] == name && row["program"] == program)
        .unwrap_or_else(|| panic!("{name} {program}: {document:#}"))
}

/// Answers that state each value in another spelling the collection laws identify: a set with
/// its unit twice (`.Set .Set`), a set in another order. Each is the definition's value, so
/// k-rust's canonical form makes it one term with the definition's end.
const RESPELLED: Answers<'static> = Answers {
    print: r#"{"end": "final", "readings": [], "cells": {"out": "3", "seen": ".Set .Set"}}"#,
    seen: r#"{"end": "final", "readings": [], "cells": {"out": "5", "seen": "SetItem(2) SetItem(1)"}}"#,
    fail: r#"{"end": "rejected", "readings": [], "refused": {"end": "failed", "reason": "\"fail 4\""}}"#,
};

/// Answers that differ from the definition on every program, at `<out>`, `<seen>` and the
/// reason.
const OTHER: Answers<'static> = Answers {
    print: r#"{"end": "final", "readings": [], "cells": {"out": "4", "seen": ".Set"}}"#,
    seen: r#"{"end": "final", "readings": [], "cells": {"out": "5", "seen": "SetItem(1)"}}"#,
    fail: r#"{"end": "rejected", "readings": [], "refused": {"end": "failed", "reason": "\"fail 5\""}}"#,
};

/// A `[[check]]` compares its subjects' values of its projection on each program: the subjects
/// fall into classes, the transitive closure of the comparisons that agree (`b` states each value
/// in another spelling, `.Set .Set` or a set in another order, and is in the specification's
/// class by k-rust's canonical form). A split is `does-not-hold`, status 1 by default (a check is
/// required unless it says otherwise); the first difference between the first two classes is the
/// row's `detail`, `kink-answers/1` between two implementations. The document states each check
/// as written (`check_declarations`) and counts the verdicts (`summary.checks`); `--output text`
/// prints one line per row.
#[test]
fn a_check_partitions_its_subjects_by_the_value_they_give() {
    let dir = scratch("check-classes");
    let flow = format!(
        "{}{}{}{}{}{}",
        subject(&dir, "a", RIGHT, ""),
        subject(&dir, "b", RESPELLED, ""),
        subject(&dir, "c", OTHER, ""),
        check("end", "out", "\"all\"", ""),
        check("acc", "accepts", "\"all\"", ""),
        check("legs", "out", "[\"a\", \"c\"]", ""),
    );
    let (document, status) = checked(&dir, &flow, &[]);
    assert_eq!(status, EXIT_NO, "{document:#}");
    let split = json!([
        "does-not-hold",
        [["specification", "a", "b"], ["c"]],
        [],
        null,
        1
    ]);
    for program in ["print", "seen", "fail"] {
        assert_eq!(check_row(&document, "end", program), split, "{program}");
    }
    assert_eq!(
        check_row(&document, "acc", "print"),
        json!(["holds", [["specification", "a", "b", "c"]], [], null, 0])
    );
    assert_eq!(check_row(&document, "acc", "fail"), split);
    assert_eq!(
        full_row(&document, "legs", "print")["detail"],
        json!({"subjects": ["a", "c"], "difference": {"format": "kink-answers/1", "at": "cell",
               "cell": "out", "first": "3", "second": "4"}}),
        "{document:#}"
    );
    assert_eq!(
        full_row(&document, "end", "print")["detail"]["subjects"],
        json!(["specification", "c"])
    );
    assert_eq!(
        full_row(&document, "end", "print")["specification_apart"],
        false
    );
    assert_eq!(
        document["summary"]["checks"],
        json!({"holds": 2, "does-not-hold": 7, "inconclusive": 0, "waived": 0,
               "specification_apart": 0}),
        "{document:#}"
    );
    assert_eq!(
        document["check_declarations"][0],
        json!({"name": "end", "projection": "out", "subjects": ["specification", "a", "b", "c"],
               "relation": "equal", "required": true})
    );
    assert!(document["implementations"][0].get("agrees_with").is_none());
    let text = kink_flow::compare::text(&document).unwrap();
    assert!(
        text.contains(
            "end print (required): does-not-hold {specification, a, b} | {c}: first difference \
             between specification and c: "
        ),
        "{text}"
    );
    assert!(
        text.contains("acc print (required): holds {specification, a, b, c}\n"),
        "{text}"
    );
    assert!(
        text.contains("; checks: 2 holds, 7 does-not-hold, 0 inconclusive, 0 waived;"),
        "{text}"
    );
}

/// A function of the definition left in an answer makes it different from the definition's end
/// and from another answer, the difference's `unevaluated` naming the function and the answer:
/// nothing is evaluated, since an answer states a value (`1 +Int 2` is not the answer `3`, and
/// `"fail " +String "4"` is not the reason `"fail 4"`). So the check splits, never `undecided`.
#[test]
fn a_function_left_in_an_answer_makes_it_different() {
    let dir = scratch("unevaluated");
    let unevaluated = Answers {
        print: r#"{"end": "final", "readings": [], "cells": {"out": "1 +Int 2", "seen": ".Set"}}"#,
        fail: r#"{"end": "rejected", "readings": [], "refused": {"end": "failed", "reason": "\"fail \" +String \"4\""}}"#,
        ..RIGHT
    };
    let flow = format!(
        "{}{}{}{}",
        subject(&dir, "a", RIGHT, ""),
        subject(&dir, "b", unevaluated, ""),
        check("legs", "out", "[\"a\", \"b\"]", ""),
        check("all", "out", "\"all\"", ""),
    );
    let (document, status) = checked(&dir, &flow, &[]);
    assert_eq!(status, EXIT_NO, "{document:#}");
    let entry = entry(&document, "b", "print", "out");
    assert_eq!(entry["verdict"], "different", "{document:#}");
    assert_eq!(
        entry["difference"]["unevaluated"], "unevaluated `_+Int_` in the implementation's answer",
        "{document:#}"
    );
    for (program, classes) in [
        ("print", json!([["a"], ["b"]])),
        ("fail", json!([["a"], ["b"]])),
        ("seen", json!([["a", "b"]])),
    ] {
        assert_eq!(
            check_row(&document, "legs", program)[1],
            classes,
            "{program}: {document:#}"
        );
    }
    assert_eq!(
        check_row(&document, "all", "print"),
        json!([
            "does-not-hold",
            [["specification", "a"], ["b"]],
            [],
            null,
            1
        ]),
        "{document:#}"
    );
    assert_eq!(
        full_row(&document, "legs", "print")["detail"],
        json!({"subjects": ["a", "b"], "difference": {"format": "kink-answers/1", "at": "cell",
               "cell": "out", "first": "3", "second": "1 +Int 2",
               "unevaluated": "unevaluated `_+Int_` in the second answer"}}),
        "{document:#}"
    );
    let refused = &full_row(&document, "legs", "fail")["detail"]["difference"];
    assert_eq!(
        json!([refused["format"], refused["at"]]),
        json!(["kink-answers/1", "refused"]),
        "{document:#}"
    );
    assert!(
        refused["unevaluated"]
            .as_str()
            .is_some_and(|reason| reason.starts_with("unevaluated `_+String_")
                && reason.ends_with("` in the second answer")),
        "{document:#}"
    );
}

/// The specification alone against two implementations that agree is `specification_apart`,
/// which needs two or more legs: with one leg it is that leg's view's difference. A check waiver
/// states one partition: `waived` (status 0) where the classes are its `apart` against the rest,
/// `lapsed` (status 1) where the check holds with both sides answering. A check `required =
/// false` states its `reason`, is listed with it, and decides no status but a lapsed waiver's.
#[test]
fn a_check_flags_the_specification_apart_and_reads_its_waivers() {
    let dir = scratch("check-waivers");
    let seven = Answers {
        print: r#"{"end": "final", "readings": [], "cells": {"out": "7", "seen": ".Set"}}"#,
        ..RIGHT
    };
    let waiver = |name: &str, program: &str| {
        format!(
            "[[waiver]]\ncheck = \"{name}\"\nprogram = \"{program}\"\napart = [\"c\"]\ncites = \
             \"c's reading\"\nreason = \"c reads the program otherwise\"\n\n"
        )
    };
    let flow = format!(
        "{}{}{}{}{}{}{}{}{}{}{}",
        subject(&dir, "f", seven, ""),
        subject(&dir, "g", seven, ""),
        subject(&dir, "a", RIGHT, ""),
        subject(&dir, "c", OTHER, ""),
        check("apart", "out", "[\"specification\", \"f\", \"g\"]", ""),
        check("one", "out", "[\"specification\", \"f\"]", ""),
        check("known", "out", "[\"specification\", \"a\", \"c\"]", ""),
        check("acc", "accepts", "[\"specification\", \"a\", \"c\"]", ""),
        check(
            "reported",
            "out",
            "[\"specification\", \"a\", \"c\"]",
            "required = false\nreason = \"c is a draft\"\n"
        ),
        waiver("known", "print"),
        waiver("acc", "print"),
    );
    let (document, status) = checked(&dir, &flow, &[]);
    assert_eq!(status, EXIT_NO, "{document:#}");
    let apart = full_row(&document, "apart", "print");
    assert_eq!(apart["specification_apart"], true, "{apart:#}");
    assert_eq!(
        check_row(&document, "apart", "print"),
        json!([
            "does-not-hold",
            [["specification"], ["f", "g"]],
            [],
            null,
            1
        ])
    );
    assert_eq!(
        full_row(&document, "one", "print")["specification_apart"],
        false
    );
    let known = full_row(&document, "known", "print");
    assert_eq!(
        json!([
            known["verdict"],
            known["status"],
            known["waiver"]["outcome"]
        ]),
        json!(["waived", 0, "waived"]),
        "{known:#}"
    );
    assert_eq!(
        check_row(&document, "known", "seen")[0],
        "does-not-hold",
        "a waiver names one program"
    );
    let lapsed = full_row(&document, "acc", "print");
    assert_eq!(
        json!([
            lapsed["verdict"],
            lapsed["status"],
            lapsed["waiver"]["outcome"]
        ]),
        json!(["holds", 1, "lapsed"]),
        "{lapsed:#}"
    );
    assert_eq!(
        check_row(&document, "reported", "print"),
        json!([
            "does-not-hold",
            [["specification", "a"], ["c"]],
            [],
            null,
            0
        ])
    );
    assert_eq!(
        document["check_declarations"][4]["reason"], "c is a draft",
        "{document:#}"
    );
    let waivers = document["waivers"]
        .as_array()
        .unwrap()
        .iter()
        .map(|waiver| json!([waiver["check"], waiver["program"], waiver["outcome"]]))
        .collect::<Vec<_>>();
    assert_eq!(
        waivers,
        vec![
            json!(["known", "print", "waived"]),
            json!(["acc", "print", "lapsed"])
        ]
    );
    assert_eq!(
        document["summary"]["waivers"],
        json!({"waived": 1, "lapsed": 1, "not-waived": 0})
    );
    assert_eq!(document["summary"]["checks"]["specification_apart"], 1);
    let text = kink_flow::compare::text(&document).unwrap();
    assert!(
        text.contains(
            "known print (required): waived {specification, a} | {c} (waived: c's reading)"
        ),
        "{text}"
    );
    assert!(
        text.contains("acc print (required): holds {specification, a, c} (waiver lapsed)\n"),
        "{text}"
    );
    assert!(
        text.contains("reported print (reported): does-not-hold"),
        "{text}"
    );
}

/// A subject that gives no value (a failed run) stands beside the classes and splits nothing:
/// fewer than two answers is `inconclusive` (`too-few-answers`, status 0, the failed row carrying
/// its own status). (A pair the front end leaves undecided, which the closure does not decide, is
/// `undecided`, status 3: kink-flow's own front end decides every comparison of two ground
/// answers, so the unit test `a_partition_is_the_closure_of_the_agreements` states it.) A reason
/// one rejecting subject does not state is compared by none:
/// the refusals are compared on their end alone (`unstated`), so the relation stays an equality.
#[test]
fn a_check_is_inconclusive_or_compares_the_common_part() {
    let dir = scratch("check-inconclusive");
    let crash = Answers {
        print: "not json",
        ..RIGHT
    };
    let reasonless = Answers {
        fail: r#"{"end": "rejected", "readings": [], "refused": {"end": "failed"}}"#,
        ..RIGHT
    };
    let flow = format!(
        "{}{}{}{}{}{}",
        subject(&dir, "e", crash, ""),
        subject(&dir, "r", reasonless, ""),
        subject(&dir, "c", OTHER, ""),
        check("few", "out", "[\"specification\", \"e\"]", ""),
        check("common", "accepts", "[\"specification\", \"r\", \"c\"]", ""),
        check("whole", "accepts", "[\"specification\", \"c\"]", ""),
    );
    let (document, _) = checked(&dir, &flow, &[]);
    assert_eq!(
        check_row(&document, "few", "print"),
        json!([
            "inconclusive",
            [["specification"]],
            [["e", "no-answer"]],
            "too-few-answers",
            0
        ]),
        "{document:#}"
    );
    assert_eq!(
        full_row(&document, "few", "print")["beside"][0]["detail"],
        "`e`'s run failed (malformed)"
    );
    let common = full_row(&document, "common", "fail");
    assert_eq!(
        json!([common["verdict"], common["unstated"]]),
        json!(["holds", ["reason"]]),
        "{common:#}"
    );
    // Where every rejection states its reason, the reasons are compared.
    assert_eq!(check_row(&document, "whole", "fail")[0], "does-not-hold");
}

/// A check reads the definition's side only through its subjects' views, so where the definition
/// has no end (here cut by `[budget]`) the specification stands beside the classes (`no-end`) and
/// each implementation subject of a check with two or more implementation subjects is asked, its
/// views' rows staying the definition's `not-compared`. One beside the specification alone is not
/// asked there, where it could decide nothing; a subject that spends its own budget
/// (`exhausted`) gives no value.
#[test]
fn a_check_compares_its_implementations_where_the_definition_has_no_end() {
    let dir = scratch("check-no-end");
    let other = Answers {
        seen: r#"{"end": "final", "readings": [], "cells": {"out": "6", "seen": "SetItem(1) SetItem(2)"}}"#,
        ..RIGHT
    };
    let exhausted = Answers {
        seen: r#"{"end": "exhausted", "readings": [], "reason": "out of fuel"}"#,
        ..RIGHT
    };
    let flow = format!(
        "{}{}{}{}{}{}{}{}",
        subject(&dir, "a", RIGHT, ""),
        subject(&dir, "b", RIGHT, ""),
        subject(&dir, "c", other, ""),
        subject(&dir, "x", exhausted, ""),
        subject(&dir, "lone", RIGHT, ""),
        check(
            "legs",
            "out",
            "[\"specification\", \"a\", \"b\", \"c\"]",
            ""
        ),
        check("tired", "accepts", "[\"a\", \"x\"]", ""),
        check("alone", "out", "[\"specification\", \"lone\"]", ""),
    );
    let head = format!(
        "{HEAD}{PROJECTIONS}[budget]\nmax_depth = 1\n\n[[observe.point]]\nname = \
         \"added\"\nbefore = [\"CLAIMS.add\"]\nstutter = \"collapse\"\ncells = [\"seen\"]\n\n"
    );
    let (document, _) = compare_flow(&dir, &head, &flow, &[]);
    assert_eq!(
        class(&document, "seen"),
        "comparable-prefix",
        "{document:#}"
    );
    assert_eq!(
        check_row(&document, "legs", "seen"),
        json!([
            "does-not-hold",
            [["a", "b"], ["c"]],
            [["specification", "no-end"]],
            null,
            1
        ]),
        "{document:#}"
    );
    assert_eq!(
        entry(&document, "a", "seen", "out")["verdict"],
        "not-compared"
    );
    assert!(row(&document, "c", "seen")["answer"].is_object());
    assert!(row(&document, "lone", "seen")["answer"].is_null());
    assert_eq!(
        check_row(&document, "alone", "seen"),
        json!([
            "inconclusive",
            [],
            [["specification", "no-end"], ["lone", "no-answer"]],
            "too-few-answers",
            0
        ])
    );
    assert_eq!(
        check_row(&document, "tired", "seen"),
        json!([
            "inconclusive",
            [["a"]],
            [["x", "no-answer"]],
            "too-few-answers",
            0
        ])
    );
}

/// `[[end]] incomplete = true` says that a run ending there has no value yet: the specification
/// and an implementation that refuse at that end stand beside the classes (`incomplete`), which
/// splits nothing and is no failure (status 0). The lock records them (`incomplete`), since a
/// subject that moves from incomplete to an answer moves the evidence.
#[test]
fn an_incomplete_end_gives_no_value() {
    let dir = scratch("check-incomplete");
    let lock = dir.join("kink.lock");
    let lock_arg = lock.to_str().unwrap().to_owned();
    let head = format!("{HEAD}{PROJECTIONS}").replace(
        "function = \"failed\"\nreason = \"why\"\n",
        "function = \"failed\"\nreason = \"why\"\nincomplete = true\n",
    );
    let flow = format!(
        "{}{}{}",
        subject(&dir, "a", RIGHT, ""),
        subject(&dir, "c", OTHER, ""),
        check("acc", "accepts", "\"all\"", ""),
    );
    let (document, status) = compare_flow(&dir, &head, &flow, &["--lock", &lock_arg]);
    assert_eq!(status, EXIT_YES, "{document:#}");
    assert_eq!(
        check_row(&document, "acc", "fail"),
        json!([
            "inconclusive",
            [],
            [
                ["specification", "incomplete"],
                ["a", "incomplete"],
                ["c", "incomplete"]
            ],
            "too-few-answers",
            0
        ]),
        "{document:#}"
    );
    let section = fs::read_to_string(&lock).unwrap();
    assert!(
        section.contains(
            "[[compare.check]]\ncheck = \"acc\"\nprogram = \"fail\"\nrequired = true\nverdict = \
             \"inconclusive\"\nclasses = []\nincomplete = [\"specification\", \"a\", \"c\"]\n\
             reason = \"too-few-answers\"\n"
        ),
        "{section}"
    );
}

/// What a manifest may not declare of a check, each refused at its key: a name twice, or one
/// kink-flow answers itself; a projection that is not one, or one a value of two subjects is not
/// compared under; a subject that is none, named twice, alone, without a view of the projection
/// or omitting a cell it compares; another relation; a report-only check without its `reason`,
/// or a `reason` beside a required one. A check waiver names a declared check, a program, and in
/// `apart` subjects of the check, never `specification` and never all of its implementations;
/// one partition is waived once. An implementation is never named `specification`, and
/// `agrees_with` is refused with what replaces it.
#[test]
fn a_check_and_its_waivers_are_refused_at_their_keys() {
    let dir = scratch("check-errors");
    let two = format!(
        "{PROJECTIONS}{}{}",
        subject(&dir, "a", RIGHT, ""),
        subject(&dir, "b", RIGHT, "")
    );
    let refusals = [
        (
            check("c", "out", "\"all\"", "") + &check("c", "out", "\"all\"", ""),
            "check[1].name: `c` is declared twice (check[0] declares it first)",
        ),
        (
            check("view", "out", "\"all\"", ""),
            "check[0].name: `view` is a check kink-flow answers itself",
        ),
        (
            check("subjects-equal", "out", "\"all\"", ""),
            "check[0].name: `subjects-equal` is the name of a check kink-flow's documents answer",
        ),
        (
            check("c", "nope", "\"all\"", ""),
            "check[0].projection: `nope` is no projection of the flow (its projections: `out`, \
             `accepts`)",
        ),
        (
            check("c", "out", "[\"a\", \"z\"]", ""),
            "check[0].subjects[1]: `z` is no subject of the flow",
        ),
        (
            check("c", "out", "[\"a\", \"a\"]", ""),
            "check[0].subjects[1]: `a` is named twice (check[0].subjects[0] names it first)",
        ),
        (
            check("c", "out", "[\"a\"]", ""),
            "check[0].subjects: names one subject: a check compares at least two",
        ),
        (
            check("c", "out", "\"some\"", ""),
            "check[0].subjects: expected \"all\", or an array of subjects",
        ),
        (
            check("c", "out", "\"all\"", "relation = \"near\"\n"),
            "check[0].relation: `near` is no relation a check takes: `equal`",
        ),
        (
            check("c", "out", "\"all\"", "required = false\n"),
            "check[0].reason: missing: `required = false` makes the check report-only",
        ),
        (
            check("c", "out", "\"all\"", "reason = \"why\"\n"),
            "check[0].reason: explains a check that is required",
        ),
        (
            check("c", "out", "\"all\"", "zz = 1\n"),
            "check[0].zz: unknown key; the table takes `name`, `projection`, `subjects`, \
             `relation`, `required`, `reason`",
        ),
        (
            check("c", "out", "\"all\"", "")
                + "[[waiver]]\ncheck = \"d\"\nprogram = \"print\"\napart = [\"a\"]\ncites = \
                   \"x\"\nreason = \"y\"\n",
            "waiver[0].check: `d` is no check a waiver accepts: `expectation`, `obligation`, \
             `view`, `mutation`, or a [[check]] of the flow (its checks: `c`)",
        ),
        (
            check("c", "out", "\"all\"", "")
                + "[[waiver]]\ncheck = \"c\"\nprogram = \"print\"\napart = [\"specification\"]\n\
                   cites = \"x\"\nreason = \"y\"\n",
            "waiver[0].apart[0]: names `specification`: the specification is never waived apart",
        ),
        (
            check("c", "out", "\"all\"", "")
                + "[[waiver]]\ncheck = \"c\"\nprogram = \"print\"\napart = [\"a\", \"b\"]\n\
                   cites = \"x\"\nreason = \"y\"\n",
            "waiver[0].apart: names every implementation of the check `c`: the specification \
             would stand alone against them",
        ),
        (
            check("c", "out", "[\"a\", \"b\"]", "")
                + "[[waiver]]\ncheck = \"c\"\nprogram = \"print\"\napart = [\"a\", \"b\"]\n\
                   cites = \"x\"\nreason = \"y\"\n",
            "waiver[0].apart: names every subject of the check `c`",
        ),
        (
            check("c", "out", "\"all\"", "")
                + "[[waiver]]\ncheck = \"c\"\nprogram = \"nope\"\napart = [\"a\"]\ncites = \
                   \"x\"\nreason = \"y\"\n",
            "waiver[0].program: `nope` is no program of the flow",
        ),
        (
            check("c", "out", "\"all\"", "")
                + "[[waiver]]\ncheck = \"c\"\nprogram = \"print\"\napart = [\"a\"]\ncites = \
                   \"x\"\nreason = \"y\"\n[[waiver]]\ncheck = \"c\"\nprogram = \"print\"\napart \
                   = [\"b\"]\ncites = \"x\"\nreason = \"y\"\n",
            "waiver[1]: the partition of `c` on `print` is waived twice",
        ),
        (
            check("c", "out", "\"all\"", "")
                + "[[waiver]]\ncheck = \"c\"\nprogram = \"print\"\napart = [\"a\"]\nview = \
                   \"out\"\ncites = \"x\"\nreason = \"y\"\n",
            "waiver[0].view: is no key of a waiver of `c`, which takes `program`, `apart`",
        ),
    ];
    let waiver = |check: &str, apart: &str| {
        format!(
            "[[waiver]]\ncheck = \"{check}\"\nprogram = \"print\"\n{apart}cites = \"x\"\nreason \
             = \"y\"\n"
        )
    };
    let more = [
        (
            "[[projection]]\nname = \"snap\"\nkind = \"accepts\"\nrelation = \"snapshot\"\n\n"
                .to_owned()
                + &check("c", "snap", "\"all\"", ""),
            "check[0].projection: `snap` is a snapshot projection, judged against an accepted \
             value: a check compares under an `end` or `accepts` projection",
        ),
        (
            check("c", "out", "\"all\"", "") + &waiver("c", ""),
            "waiver[0].apart: missing",
        ),
        (
            check("c", "out", "[\"specification\", \"a\"]", "") + &waiver("c", "apart = [\"b\"]\n"),
            "waiver[0].apart[0]: `b` is no subject of the check `c` (its subjects: \
             `specification`, `a`)",
        ),
        (
            check("c", "out", "\"all\"", "") + &waiver("c", "apart = [\"a\", \"a\"]\n"),
            "waiver[0].apart[1]: `a` is named twice (waiver[0].apart[0] names it first)",
        ),
        (
            "[citations]\nform = \"kk\"\n\n".to_owned()
                + &check("c", "out", "\"all\"", "")
                + &waiver("c", "apart = [\"a\"]\n"),
            "waiver[0].cites: `x` is no catalogue entry's id: under [citations] form = \"kk\" a \
             waiver of the check `c` cites one in full",
        ),
    ];
    for (declarations, expected) in refusals
        .into_iter()
        .chain(more.iter().map(|(d, e)| (d.clone(), *e)))
    {
        let error = refused(&dir, &format!("{two}{declarations}"));
        assert!(error.starts_with(expected), "{error}\nexpected: {expected}");
    }
    let error = refused(
        &dir,
        &format!("{PROJECTIONS}{}", check("c", "out", "\"all\"", "")),
    );
    assert!(
        error.starts_with(
            "check[0].subjects: \"all\" is the specification alone, since the flow declares no \
             implementation"
        ),
        "{error}"
    );
    // A subject without a view of the projection, or omitting a cell it compares.
    let inline = format!(
        "{PROJECTIONS}{}{}{}",
        implementation(&dir, "a", RIGHT, ""),
        subject(&dir, "b", RIGHT, ""),
        check("c", "out", "[\"a\", \"b\"]", "")
    );
    assert!(
        refused(&dir, &inline)
            .starts_with("check[0].subjects[0]: `a` declares no view of the projection `out`"),
        "{}",
        refused(&dir, &inline)
    );
    let omits = format!(
        "{PROJECTIONS}{}{}{}",
        subject(&dir, "a", RIGHT, "omits = [\"seen\"]\n"),
        subject(&dir, "b", RIGHT, ""),
        check("c", "out", "[\"a\", \"b\"]", "")
    );
    assert!(
        refused(&dir, &omits).starts_with(
            "check[0].subjects[0]: `a` omits `seen`, which the projection `out` compares"
        ),
        "{}",
        refused(&dir, &omits)
    );
    let error = refused(&dir, &subject(&dir, "specification", RIGHT, ""));
    assert!(
        error.starts_with("implementation[0].name: `specification` names the flow's specification"),
        "{error}"
    );
    let error = refused(&dir, &subject(&dir, "a", RIGHT, "agrees_with = \"b\"\n"));
    assert!(
        error.starts_with("implementation[0].agrees_with: is `[[check]]`: name the specification"),
        "{error}"
    );
}

/// `compare ARGS...` on `dir`'s flow of `head` and `implementations`.
fn compare_flow(dir: &Path, head: &str, implementations: &str, args: &[&str]) -> (Value, u8) {
    fs::write(dir.join("FLOW.toml"), format!("{head}{implementations}")).unwrap();
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse("compare", CommandFiles::default(), &args).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).expect("the command's thread does not panic")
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

/// A definition with a set cell (`<seen>`, which `add N ;` grows), a map cell (`<env>`, which
/// `put K V ;` binds) and a refused end whose reason is a set, so that an answer can state a set
/// or map concatenation that has no value.
const BAGS_K: &str = r#"
module BAGS-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "add" Int ";" Stmt [symbol(add)]
                | "put" Int Int ";" Stmt [symbol(put)]
                | "end" [symbol(end)]
                | "fail" [symbol(fail)]
endmodule

module BAGS
  imports BAGS-SYNTAX
  imports BASIC-K
  imports SET
  imports MAP
  imports INT
  imports BOOL
  configuration <T> <k> $PGM:Stmt </k> <seen> .Set </seen> <env> .Map </env> </T>

  rule [add]: <k> add I ; S => S ... </k> <seen> X => X SetItem(I) </seen>
  rule [put]: <k> put A B ; S => S ... </k> <env> M => M [ A <- B ] </env>
  rule [end]: <k> end => .K ... </k>

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> _:SeenCell _:EnvCell </T>) => true
  rule done(_) => false [owise]

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> fail </k> _:SeenCell _:EnvCell </T>) => true
  rule failed(_) => false [owise]

  syntax Set ::= why(TCell) [function, symbol(why)]
  rule why(<T> <k> fail </k> _:SeenCell _:EnvCell </T>) => SetItem(7)
endmodule
"#;

/// A SET or MAP concatenation two of whose operands certainly share an element or a key has no
/// value (kk:t35-set-concat-overlap), so an answer that states one is no value of the cell: the
/// comparison is `different`, its difference's `no_value` naming the concatenation, what its
/// operands share and the answer, whether the duplicate is a set's element or a map's key, in a
/// cell or in a refusal's reason. Two answers that state the same such term are different too,
/// never one canonical form. The same answers without the duplicate (a set written in another
/// order) agree.
#[test]
fn an_answer_whose_set_or_map_shares_an_element_has_no_value() {
    let dir = scratch("no-value");
    fs::write(dir.join("bags.k"), BAGS_K).unwrap();
    let head = "[spec]\nentry = \"bags.k\"\nmain_module = \"BAGS\"\nsyntax_module = \
                \"BAGS-SYNTAX\"\n\n[[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
                [[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \"why\"\n\n\
                [[program]]\nid = \"bags\"\ntext = \"add 1 ; add 2 ; put 1 2 ; end\"\n\n\
                [[program]]\nid = \"fail\"\ntext = \"fail\"\n\n[[projection]]\nname = \
                \"cells\"\ncompare = [\"seen\", \"env\"]\n\n[[projection]]\nname = \
                \"accepts\"\nkind = \"accepts\"\n\n";
    let subject = |name: &str, seen: &str, env: &str, reason: &str| {
        let script = format!("{name}.sh");
        fs::write(
            dir.join(&script),
            format!(
                "req=$(cat)\ncase \"$req\" in\n  *'\"$text\":\"fail\"'*) printf '%s\\n' \
                 '{{\"end\": \"rejected\", \"readings\": [], \"refused\": {{\"end\": \
                 \"failed\", \"reason\": \"{reason}\"}}}}' ;;\n  *) printf '%s\\n' '{{\"end\": \
                 \"final\", \"readings\": [], \"cells\": {{\"seen\": \"{seen}\", \"env\": \
                 \"{env}\"}}}}' ;;\nesac\n"
            ),
        )
        .unwrap();
        format!(
            "[[implementation]]\nname = \"{name}\"\ngiven = \"inputs\"\ncommand = [\"sh\", \
             \"{script}\"]\nviews = [{{ projection = \"accepts\" }}, {{ projection = \
             \"cells\" }}]\n\n"
        )
    };
    let flow = format!(
        "{}{}{}{}{}{}",
        subject("right", "SetItem(2) SetItem(1)", "1 |-> 2", "SetItem(7)"),
        subject(
            "twice",
            "SetItem(1) SetItem(1) SetItem(2)",
            "1 |-> 2",
            "SetItem(7) SetItem(7)"
        ),
        subject(
            "again",
            "SetItem(1) SetItem(1) SetItem(2)",
            "1 |-> 2",
            "SetItem(7) SetItem(7)"
        ),
        subject(
            "rebound",
            "SetItem(1) SetItem(2)",
            "1 |-> 2 1 |-> 3",
            "SetItem(7)"
        ),
        check("pair", "cells", "[\"twice\", \"again\"]", ""),
        check("all", "cells", "\"all\"", ""),
    );
    let (document, status) = compare_flow(&dir, head, &flow, &[]);
    assert_eq!(status, EXIT_NO, "{document:#}");
    assert_eq!(
        entry(&document, "right", "bags", "cells")["verdict"],
        "equal",
        "{document:#}"
    );
    let twice = entry(&document, "twice", "bags", "cells");
    assert_eq!(twice["verdict"], "different", "{document:#}");
    assert_eq!(
        twice["difference"]["no_value"],
        "no value: `_Set_` shares `SetItem ( 1 )` in the implementation's answer",
        "{document:#}"
    );
    assert!(
        twice["difference"].get("unevaluated").is_none(),
        "{document:#}"
    );
    let rebound = entry(&document, "rebound", "bags", "cells");
    assert_eq!(
        json!([
            rebound["verdict"],
            rebound["difference"]["cell"],
            rebound["distance"]
        ]),
        json!(["different", "env", {"differing_cells": 1, "compared_cells": 2}]),
        "{document:#}"
    );
    assert_eq!(
        rebound["difference"]["no_value"],
        "no value: `_Map_` shares `1` in the implementation's answer",
        "{document:#}"
    );
    // Two answers stating one term with no value are two classes, not one.
    let pair = check_row(&document, "pair", "bags");
    assert_eq!(
        json!([pair[0], pair[1]]),
        json!(["does-not-hold", [["twice"], ["again"]]]),
        "{document:#}"
    );
    assert_eq!(
        full_row(&document, "pair", "bags")["detail"]["difference"]["no_value"],
        "no value: `_Set_` shares `SetItem ( 1 )` in the first answer",
        "{document:#}"
    );
    let refused = &full_row(&document, "pair", "fail")["detail"]["difference"];
    assert_eq!(
        json!([refused["at"], refused["no_value"]]),
        json!([
            "refused",
            "no value: `_Set_` shares `SetItem ( 7 )` in the first answer"
        ]),
        "{document:#}"
    );
    assert_eq!(
        check_row(&document, "all", "bags")[1],
        json!([
            ["specification", "right"],
            ["twice"],
            ["again"],
            ["rebound"]
        ]),
        "{document:#}"
    );
    assert_eq!(
        check_row(&document, "all", "fail")[1],
        json!([["specification", "right", "rebound"], ["twice"], ["again"]]),
        "{document:#}"
    );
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

/// `[[compare.check]]` persists `required = true|false` in `kink.lock`, and flipping `required`
/// makes `--locked` (and `--locked --only`) report `stale` with a clear stderr line naming the
/// `required` change.
#[test]
fn check_lock_persists_required_and_detects_required_flip() {
    let dir = scratch("check-lock-required");
    let lock = dir.join("kink.lock");
    let lock_arg = lock.display().to_string();
    let flow = |advisory: bool| {
        let extra = if advisory {
            "required = false\nreason = \"advisory check\"\n"
        } else {
            ""
        };
        format!(
            "{}{}{}{}",
            subject(&dir, "a", RIGHT, ""),
            subject(&dir, "b", RIGHT, ""),
            check("blocking", "out", "[\"a\", \"b\"]", ""),
            check("toggle", "out", "[\"a\", \"b\"]", extra),
        )
    };

    let (written, status) = checked(&dir, &flow(true), &["--lock", &lock_arg]);
    assert_eq!(status, EXIT_YES, "{written:#}");
    assert_eq!(written["lock"]["status"], "created", "{written:#}");
    let section = fs::read_to_string(&lock).unwrap();
    assert!(
        section.contains(
            "[[compare.check]]\ncheck = \"blocking\"\nprogram = \"print\"\nrequired = true\n\
             verdict = \"holds\"\nclasses = [[\"a\", \"b\"]]\n"
        ),
        "{section}"
    );
    assert!(
        section.contains(
            "[[compare.check]]\ncheck = \"toggle\"\nprogram = \"print\"\nrequired = false\n\
             verdict = \"holds\"\nclasses = [[\"a\", \"b\"]]\n"
        ),
        "{section}"
    );

    let (locked, status) = checked(&dir, &flow(true), &["--lock", &lock_arg, "--locked"]);
    assert_eq!(status, EXIT_YES, "{locked:#}");
    assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");

    // Flip `toggle` from `required = false` to `required = true`: both `--locked` and
    // `--locked --only` report `stale` and name the `required` change.
    for args in [
        vec!["--lock", &lock_arg, "--locked"],
        vec![
            "--lock", &lock_arg, "--locked", "--only", "a", "--only", "b",
        ],
    ] {
        let (stale, status) = checked(&dir, &flow(false), &args);
        assert_eq!(status, EXIT_NO, "{args:?}: {stale:#}");
        assert_eq!(stale["lock"]["status"], "stale", "{args:?}: {stale:#}");
        let change = stale["lock"]["check_changes"]
            .as_array()
            .unwrap_or_else(|| panic!("{stale:#}"))
            .iter()
            .find(|change| change["check"] == "toggle" && change["program"] == "print")
            .cloned()
            .unwrap_or_else(|| panic!("{stale:#}"));
        assert_eq!(
            change,
            json!({
                "check": "toggle",
                "program": "print",
                "recorded": {"required": false, "verdict": "holds", "classes": [["a", "b"]],
                             "incomplete": null, "reason": null},
                "now": {"required": true, "verdict": "holds", "classes": [["a", "b"]],
                        "incomplete": null, "reason": null},
            }),
            "{args:?}"
        );
        let lines = kink_flow::lock::stale_lines(&stale);
        assert!(
            lines.iter().any(|line| line.ends_with(
                "toggle print: check recorded holds {a, b} (report-only), now holds {a, b} (required)"
            )),
            "{args:?}: {lines:#?}"
        );
    }
}

/// The slower runs of checks: the lock.
mod kink_tier {
    use super::*;

    /// The reading every leaf of a run from `CLAIMS_K`'s admitted start lists: the start writes
    /// `<generatedCounter>`'s content itself (k-rust `KompiledStart::admit`, kink-native
    /// `execution::admitted_start`), so the definition's side of every difference carries it.
    const START_COUNTER: &str = "kk:t439-kompiled-start#initializer-value";

    /// The readings a default-mode end at a rule-written selected constructor declared
    /// `functional{}()` records since INTEG9 (T400-END (C), main 3cd3079e18): its claim that each
    /// element of its pattern is a reached state rests on the count its path owes, t400's
    /// `one-value` beside t397's `functional-axiom`. Decided readings, so no verdict moves.
    const END_COUNT: [&str; 2] = [
        "kk:t397-functional-attribute-alone#functional-axiom",
        "kk:t400-ctor-functional#one-value",
    ];

    /// The lock's `[compare]` section holds each check row (`[[compare.check]]`: the
    /// determination before any waiver, its classes), and `--locked` checks them: a row that
    /// moves while no row against the definition does is `stale`, also under `--only` naming
    /// every implementation subject, with a line naming the two partitions. A row one of whose
    /// subjects gave no answer keeps its recorded row where the record, restricted to the subjects
    /// that answered, is the live partition. A section of a build before checks, which holds
    /// `[[compare.pair]]`, is stale. A flow without a check has no check row.
    #[test]
    #[ignore = "kink"]
    fn a_lock_records_and_checks_the_checks() {
        let dir = scratch("check-lock");
        let lock = dir.join("kink.lock");
        let lock_arg = lock.to_str().unwrap().to_owned();
        let flow = |b: Answers<'_>| {
            format!(
                "{}{}{}",
                subject(&dir, "a", RIGHT, ""),
                subject(&dir, "b", b, ""),
                check("legs", "out", "[\"a\", \"b\"]", ""),
            )
        };
        let (written, _) = checked(&dir, &flow(RIGHT), &["--lock", &lock_arg]);
        assert_eq!(written["lock"]["status"], "created", "{written:#}");
        let section = fs::read_to_string(&lock).unwrap();
        assert!(
            section.contains(
                "[[compare.check]]\ncheck = \"legs\"\nprogram = \"print\"\nrequired = true\n\
                 verdict = \"holds\"\nclasses = [[\"a\", \"b\"]]\n"
            ),
            "{section}"
        );
        let (locked, _) = checked(&dir, &flow(RIGHT), &["--lock", &lock_arg, "--locked"]);
        assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");

        // `b` now differs on `print`: the check row moves.
        for args in [
            vec!["--lock", &lock_arg, "--locked"],
            vec![
                "--lock", &lock_arg, "--locked", "--only", "a", "--only", "b",
            ],
        ] {
            let (stale, status) = checked(&dir, &flow(OTHER), &args);
            assert_eq!(status, EXIT_NO, "{stale:#}");
            assert_eq!(stale["lock"]["status"], "stale", "{args:?}: {stale:#}");
            let change = stale["lock"]["check_changes"]
                .as_array()
                .unwrap_or_else(|| panic!("{stale:#}"))
                .iter()
                .find(|change| change["program"] == "print")
                .cloned()
                .unwrap_or_else(|| panic!("{stale:#}"));
            assert_eq!(
                change,
                json!({"check": "legs", "program": "print",
                       "recorded": {"required": true, "verdict": "holds", "classes": [["a", "b"]],
                                    "incomplete": null, "reason": null},
                       "now": {"required": true, "verdict": "does-not-hold", "classes": [["a"], ["b"]],
                               "incomplete": null, "reason": null}}),
                "{args:?}"
            );
            let lines = kink_flow::lock::stale_lines(&stale);
            assert!(
                lines.iter().any(|line| line.ends_with(
                    "legs print: check recorded holds {a, b}, now does-not-hold {a} | {b}"
                )),
                "{args:?}: {lines:#?}"
            );
        }

        // `b` fails on `print`: the row there keeps its record, byte for byte.
        let crash = Answers {
            print: "not json",
            ..RIGHT
        };
        let recorded = fs::read_to_string(&lock).unwrap();
        let (_, _) = checked(&dir, &flow(crash), &["--lock", &lock_arg]);
        assert_eq!(fs::read_to_string(&lock).unwrap(), recorded);
        let (undecided, _) = checked(&dir, &flow(crash), &["--lock", &lock_arg, "--locked"]);
        assert_eq!(undecided["lock"]["status"], "undecided", "{undecided:#}");

        // A section a build before checks wrote holds pair rows: stale, also under `--only`.
        fs::write(
            &lock,
            format!(
                "{recorded}\n[[compare.pair]]\nimplementation = \"a\"\nagrees_with = \"b\"\n\
                 program = \"print\"\nview = \"out\"\nverdict = \"holds\"\n"
            ),
        )
        .unwrap();
        for args in [
            vec!["--lock", &lock_arg, "--locked"],
            vec!["--lock", &lock_arg, "--locked", "--only", "a"],
        ] {
            let (stale, _) = checked(&dir, &flow(RIGHT), &args);
            assert_eq!(stale["lock"]["status"], "stale", "{args:?}: {stale:#}");
            let lines = kink_flow::lock::stale_lines(&stale);
            assert!(
                lines.iter().any(|line| line.ends_with(
                    "[[compare.pair]] is replaced by [[compare.check]]; a run without --locked \
                     rewrites the section"
                )),
                "{args:?}: {lines:#?}"
            );
        }

        // `--only a` evaluates no check with another implementation subject.
        let (only, _) = checked(&dir, &flow(RIGHT), &["--only", "a"]);
        assert_eq!(only["checks"], json!([]), "{only:#}");

        // No check, no check row.
        let _ = checked(&dir, &subject(&dir, "a", RIGHT, ""), &["--lock", &lock_arg]);
        let section = fs::read_to_string(&lock).unwrap();
        assert!(!section.contains("compare.check"), "{section}");
        assert!(!section.contains("compare.pair"), "{section}");
    }

    /// An answer's `readings` decide no verdict, so the lock records none: a `[[compare.verdict]]`
    /// row's `difference` is the difference without them and a `[[compare.check]]` row records
    /// no difference. Two runs whose answers differ only in their readings write the same
    /// section, byte for byte, and `--locked` finds the second unchanged, while its document
    /// carries both sides' readings in each difference (`definition`/`implementation` in a view's,
    /// `first`/`second` in a check's `kink-answers/1`).
    #[test]
    #[ignore = "kink"]
    fn readings_alone_never_move_the_lock() {
        const READING: &str = "kk:t440-hookless-token-dv#distinct-elements";
        let dir = scratch("readings-lock");
        let lock = dir.join("kink.lock");
        let lock_arg = lock.to_str().unwrap().to_owned();
        let read = [OTHER.print, OTHER.seen, OTHER.fail].map(|answer| {
            answer.replace(
                "\"readings\": []",
                &format!("\"readings\": [\"{READING}\"]"),
            )
        });
        let read = Answers {
            print: &read[0],
            seen: &read[1],
            fail: &read[2],
        };
        let flow = |b: Answers<'_>| {
            format!(
                "{}{}{}",
                subject(&dir, "a", RIGHT, ""),
                subject(&dir, "b", b, ""),
                check("legs", "out", "[\"a\", \"b\"]", ""),
            )
        };
        let (written, status) = checked(&dir, &flow(OTHER), &["--lock", &lock_arg]);
        assert_eq!(written["lock"]["status"], "created", "{written:#}");
        let recorded = fs::read_to_string(&lock).unwrap();
        assert!(recorded.contains("\ndifference = "), "{recorded}");
        assert!(!recorded.contains("readings"), "{recorded}");

        // The same answers but for `b`'s readings: each difference now carries both lists.
        let (locked, again) = checked(&dir, &flow(read), &["--lock", &lock_arg, "--locked"]);
        assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");
        assert_eq!(again, status, "{locked:#}");
        assert_eq!(
            entry(&locked, "b", "print", "out")["difference"]["readings"],
            // Re-pin INTEG9 (judged, a8 2026-12-03): the definition's end now also records the
            // end-count pair (`END_COUNT`); the lock stays unchanged byte for byte above and
            // below, so readings still move no lock.
            json!({
                "definition": [END_COUNT[0], END_COUNT[1], START_COUNTER],
                "implementation": [READING]
            }),
            "{locked:#}"
        );
        assert_eq!(
            full_row(&locked, "legs", "print")["detail"]["difference"]["readings"],
            json!({"first": [], "second": [READING]}),
            "{locked:#}"
        );
        let (rewritten, _) = checked(&dir, &flow(read), &["--lock", &lock_arg]);
        assert_eq!(rewritten["lock"]["status"], "unchanged", "{rewritten:#}");
        assert_eq!(fs::read_to_string(&lock).unwrap(), recorded);
    }

    /// `dir`'s definition with two more programs: `splice -1 ;`, which writes
    /// `lengthBytes(replaceAtBytes(b"abc", -1, b"xy"))` to `<out>`, a nonempty replacement at a
    /// negative index whose end is below the length (the open point `bytes-negative-start`), and
    /// `spin ;`, which never ends, so the clock (500 ms, the work budget too large to bind first)
    /// stops it on every host. Each implementation here answers both as it answers `fail 4`.
    /// A strict run stops at `splice`'s point; kink's default-mode run reads the decided
    /// `no-value` (k-rust's DECIDE4) and records it, so `splice`'s rule has no successor and the
    /// run ends where it began, a final configuration the definition rejects.
    fn no_end_head(dir: &Path) -> String {
        let k = CLAIMS_K
            .replace("  imports STRING\n", "  imports STRING\n  imports BYTES\n")
            .replace(
                "| \"fail\" Int [symbol(fail)]",
                "| \"fail\" Int [symbol(fail)]\n                | \"splice\" Int \";\" \
                 [symbol(splice)]\n                | \"spin\" \";\" [symbol(spin)]",
            )
            .replace(
                "  rule [add]:",
                "  rule [splice]: <k> splice I ; => .K ... </k> <out> _ => \
                 lengthBytes(replaceAtBytes(b\"abc\", I, b\"xy\")) </out>\n  rule \
                 [spin]: <k> spin ; => spin ; ... </k>\n  rule [add]:",
            );
        fs::write(dir.join("claims.k"), k).unwrap();
        format!(
            "{HEAD}{PROJECTIONS}[[program]]\nid = \"splice\"\ntext = \"splice -1 ;\"\n\n[[program]]\nid \
             = \"spin\"\ntext = \"spin ;\"\n\n[budget]\ntime_ms = 500\nmax_depth = 1000000000\n\
             work_factor = 1000000000000\n\n"
        )
    }

    /// Where the clock stops a run of the definition (`timeout`), the specification stands
    /// beside the classes (`no-answer`: the clock gave no answer on this host) and the
    /// implementations of a check with two of them are compared. Where the definition's run ends
    /// under a decided reading it records (`splice`, `comparable`: `bytes-negative-start` read at
    /// `no-value`), the specification is a subject of the class as at any end, and a difference
    /// against it carries the definition's reading. In the lock a row resting on a run that gave
    /// no answer (the definition's under the clock, or an implementation's that failed) keeps its
    /// record, but where the subjects that answered now split against it: that is decided
    /// whatever another host's runs give, and the section is stale.
    ///
    /// Re-pin for k-rust's t03 default (`bef21aef3d`, a default step at an emptiness left open
    /// takes `applied-blocks` and goes on), after which this test failed: `splice`'s rule has a
    /// right-hand side with no value under `no-value`, whose emptiness the definition leaves open,
    /// so the default-mode run also takes kk:t03-applied-rule-blocks' decided `applied-blocks` and
    /// records it. The definition's run still ends under decided readings only, at the same end;
    /// the difference's `definition` readings list it beside the start counter and `no-value`.
    ///
    /// Until DECIDE4 `splice`'s default-mode run stopped at the then undecided point, and the
    /// specification stood beside the classes (`no-end`). That standing is the one every program
    /// whose definition class is no end gets (`compare::claims::specification_standing` reads the
    /// class, not its cause), and is pinned on a synthetic `unknown` class at kink-flow
    /// `compare::claims::tests::a_definition_with_no_end_or_no_answer_stands_beside_the_classes`
    /// (a `comparable-prefix` one on a run, `a_check_compares_its_implementations_where_the_definition_has_no_end`).
    /// The open-point leaf a strict run gives is pinned at kink-native `tests/run_facts.rs`
    /// `a_guard_at_an_open_point_stops_and_neither_guard_lists_an_unsupported_hook`, and the
    /// clause a cause names the point by on a synthetic census at kink-flow
    /// `report::tests::a_census_names_each_open_point_its_leaves_stopped_at`.
    #[test]
    #[ignore = "kink"]
    fn a_check_where_the_clock_stops_a_run_or_a_decided_reading_ends_one() {
        let dir = scratch("check-stops");
        let lock = dir.join("kink.lock");
        let lock_arg = lock.to_str().unwrap().to_owned();
        let head = no_end_head(&dir);
        let flow = |answers: Answers<'_>| {
            format!(
                "{}{}{}",
                subject(&dir, "a", RIGHT, "time_ms = 60000\n"),
                subject(&dir, "b", answers, "time_ms = 60000\n"),
                check("legs", "accepts", "\"all\"", ""),
            )
        };
        let (document, _) = compare_flow(&dir, &head, &flow(RIGHT), &["--lock", &lock_arg]);
        assert_eq!(
            json!([class(&document, "splice"), class(&document, "spin")]),
            json!(["comparable", "timeout"]),
            "{document:#}"
        );
        assert_eq!(
            check_row(&document, "legs", "splice"),
            json!(["holds", [["specification", "a", "b"]], [], null, 0]),
            "{document:#}"
        );
        assert_eq!(
            check_row(&document, "legs", "spin"),
            json!([
                "holds",
                [["a", "b"]],
                [["specification", "no-answer"]],
                null,
                0
            ])
        );

        // `b` fails wherever it answers as on `fail 4`: its rows keep their records.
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
        assert_eq!(failed["lock"]["status"], "undecided", "{failed:#}");
        assert!(
            failed["lock"]["check_changes"]
                .as_array()
                .is_none_or(Vec::is_empty),
            "{failed:#}"
        );

        // `b` now ends where `a` rejects: on `spin`, whose definition run the clock stopped, the
        // split contradicts the record and replaces it.
        let ends = Answers {
            fail: r#"{"end": "final", "readings": [], "cells": {"out": "0", "seen": ".Set"}}"#,
            ..RIGHT
        };
        let (moved, status) =
            compare_flow(&dir, &head, &flow(ends), &["--lock", &lock_arg, "--locked"]);
        assert_eq!(status, EXIT_NO, "{moved:#}");
        assert_eq!(moved["lock"]["status"], "stale", "{moved:#}");
        let spin = moved["lock"]["check_changes"]
            .as_array()
            .unwrap_or_else(|| panic!("{moved:#}"))
            .iter()
            .find(|change| change["program"] == "spin")
            .cloned()
            .unwrap_or_else(|| panic!("{moved:#}"));
        assert_eq!(
            json!([spin["recorded"]["classes"], spin["now"]["classes"]]),
            json!([[["a", "b"]], [["a"], ["b"]]]),
            "{moved:#}"
        );
        // On `splice` `b`'s end differs from the definition's, which rests on the reading the
        // definition's run recorded.
        assert_eq!(
            entry(&moved, "b", "splice", "accepts")["difference"]["readings"],
            json!({
                "definition": [
                    "kk:t03-applied-rule-blocks#applied-blocks",
                    START_COUNTER,
                    "kk:t447-replaceat-memset-negative-start#no-value"
                ],
                "implementation": []
            }),
            "{moved:#}"
        );
    }

    /// `[[end]] incomplete` changes no run: the specification's digest and every cached record
    /// are the same with and without it.
    #[test]
    #[ignore = "kink"]
    fn an_incomplete_end_moves_no_digest() {
        let dir = scratch("check-incomplete-digest");
        let flow = format!(
            "{}{}",
            subject(&dir, "a", RIGHT, ""),
            check("acc", "accepts", "[\"specification\", \"a\"]", "")
        );
        let head = format!("{HEAD}{PROJECTIONS}");
        let (before, _) = compare_flow(&dir, &head, &flow, &[]);
        let marked = head.replace(
            "function = \"failed\"\nreason = \"why\"\n",
            "function = \"failed\"\nreason = \"why\"\nincomplete = true\n",
        );
        let (after, _) = compare_flow(&dir, &marked, &flow, &[]);
        assert_eq!(
            after["spec"]["digest"], before["spec"]["digest"],
            "{after:#}"
        );
        for program in after["programs"].as_array().unwrap() {
            assert_eq!(program["cached"], true, "{after:#}");
        }
        assert_eq!(check_row(&after, "acc", "fail")[3], "too-few-answers");
    }
}
