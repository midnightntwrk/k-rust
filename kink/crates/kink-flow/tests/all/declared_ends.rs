//! Declared ends of a K flow (`[[end]]`, README "Declared ends of a K flow"): each a K function
//! of the configuration the definition defines, evaluated at every end by kink-flow's own front
//! end, so that every reader of a declared class (program rows' `declared` and `declared_end`
//! findings, `run`'s acceptance and `accepts` projections, a grammar mutant's stated cases, and
//! `admit`'s candidates) works on a K flow as on a krs one.

use kink_flow::{
    CommandFiles, FlowCommand, FlowManifest, FrontEnd,
    cli::{EXIT_NO, EXIT_UNANSWERED, EXIT_UNASKED, EXIT_YES, dispatch},
};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};

/// A definition with a finished end (`done`: the program ran), a refused one with a reason
/// (`failed`: `fail N` has no rule, the definition refuses it), a gap (`halt N` has no rule and
/// no declared end holds), a state of both classes (`both`), and a function of `<out>` alone
/// (`printed`).
const ENDS_K: &str = r#"
module ENDS-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "fail" Int [symbol(fail)]
                | "halt" Int [symbol(halt)]
                | "both" [symbol(both)]
endmodule

module ENDS
  imports ENDS-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports STRING
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> </T>

  rule [run]: <k> print I ; => .K ... </k> <out> _ => I </out>

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> _:OutCell </T>) => true
  rule done(<T> <k> both </k> _:OutCell </T>) => true
  rule done(_) => false [owise]

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> fail _ </k> _:OutCell </T>) => true
  rule failed(<T> <k> both </k> _:OutCell </T>) => true
  rule failed(_) => false [owise]

  syntax String ::= why(TCell) [function, symbol(why)]
  rule why(<T> <k> fail I </k> _:OutCell </T>) => "fail " +String Int2String(I)

  syntax Bool ::= printed(TCell) [function, total, symbol(printed)]
  rule printed(<T> _:KCell <out> I </out> </T>) => I >Int 0

  syntax Int ::= count(TCell, Int) [function, symbol(count)]
  rule count(_, I) => I

  syntax Int ::= twice(Int) [function, symbol(twice)]
  rule twice(I) => I *Int 2

  syntax Bool ::= unlabelled(TCell) [function, total]
  rule unlabelled(_) => false

  syntax String ::= silent(TCell) [function, symbol(silent)]
  rule silent(<T> <k> halt _ </k> _:OutCell </T>) => "halt"
endmodule
"#;

const SPEC: &str =
    "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\nsyntax_module = \"ENDS-SYNTAX\"\n";

const ENDS: &str = "[[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
                    [[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \"why\"\n";

/// A fresh directory for one test, under the target's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-declared-ends-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

/// A flow of `ENDS_K` whose manifest is `SPEC` and `rest`.
fn flow(name: &str, rest: &str) -> PathBuf {
    let dir = scratch(name);
    write(&dir.join("ends.k"), ENDS_K);
    write(&dir.join("FLOW.toml"), &format!("{SPEC}\n{rest}"));
    dir
}

fn program(id: &str, text: &str) -> String {
    format!("[[program]]\nid = \"{id}\"\ntext = \"{text}\"\n\n")
}

/// `kink-flow VERB ARGS...` on `dir`'s flow with kink-flow's own front end.
fn command(dir: &Path, verb: &str, files: CommandFiles, args: &[&str]) -> (Value, u8) {
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse(verb, files, &args).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).expect("the command's thread does not panic")
}

fn coverage(dir: &Path) -> (Value, u8) {
    command(dir, "coverage", CommandFiles::default(), &["--tier", "1"])
}

/// The program row `id` of a document's `programs`.
#[track_caller]
fn program_row<'d>(document: &'d Value, id: &str) -> &'d Value {
    document["programs"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("{id}: {document:#}"))
}

/// A program row's first end's declared class, with `declared_by`, `reason_text` and the row's
/// finding.
fn declared(row: &Value) -> Value {
    let end = &row["ends"][0];
    json!([
        end["declared"],
        end["declared_by"],
        end["reason_text"],
        row["declared_end"]["finding"]
    ])
}

/// Each end's class is the definition's own functions' at it: `print 3 ;` ends `finished` by
/// `done`, `fail 4` `refused` by `failed` with `why`'s reason as K text, and `halt 5` is a gap,
/// the finding `undeclared-end` (coverage exits 1); a flow with no `[[end]]` reads no class.
#[test]
fn program_rows_carry_the_declared_class_of_each_end() {
    let programs = [
        program("print", "print 3 ;"),
        program("fail", "fail 4"),
        program("halt", "halt 5"),
    ]
    .concat();
    let dir = flow("rows", &format!("{ENDS}\n{programs}"));
    let (document, status) = coverage(&dir);
    assert_eq!(
        declared(program_row(&document, "print")),
        json!(["finished", "done", null, null]),
        "{document:#}"
    );
    assert_eq!(
        declared(program_row(&document, "fail")),
        json!(["refused", "failed", "\"fail 4\"", null]),
        "{document:#}"
    );
    // `why` returns a `String`, so the reason's document is its string as well.
    assert_eq!(
        program_row(&document, "fail")["ends"][0]["reason"],
        "fail 4",
        "{document:#}"
    );
    let halt = program_row(&document, "halt");
    assert_eq!(
        declared(halt),
        json!(["none", null, null, "undeclared-end"]),
        "{document:#}"
    );
    let detail = halt["declared_end"]["detail"].as_str().unwrap();
    assert!(detail.contains("[[end]]"), "{detail}");
    assert!(!detail.contains("k::end"), "{detail}");
    assert_eq!(status, EXIT_NO, "{document:#}");
    // The equations only the declared ends' functions reach are no obligation.
    let counts = &document["families"]["rules"]["counts"];
    assert_eq!(counts["declared_end"], 7, "{counts:#}");

    // The same corpus without `[[end]]`: no class, no finding, and those equations are
    // obligations.
    let plain = flow("rows-plain", &programs);
    let (document, _) = coverage(&plain);
    let halt = program_row(&document, "halt");
    assert!(halt["ends"][0].get("declared").is_none(), "{document:#}");
    assert!(halt.get("declared_end").is_none(), "{document:#}");
    let counts = &document["families"]["rules"]["counts"];
    assert!(counts.get("declared_end").is_none(), "{counts:#}");
}

/// A definition whose refused ends give a `String` reason with a quote and a backslash in it
/// (`failed`, by `why`) and an `Int` one (`trapped`, by `code`).
const REASONS_K: &str = r#"
module REASONS-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "fail" Int [symbol(fail)]
                | "trap" Int [symbol(trap)]
endmodule

module REASONS
  imports REASONS-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports STRING
  configuration <T> <k> $PGM:Stmt </k> </T>

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> fail _ </k> </T>) => true
  rule failed(_) => false [owise]

  syntax String ::= why(TCell) [function, symbol(why)]
  rule why(<T> <k> fail I </k> </T>) => "KK-\"" +String Int2String(I) +String "\"\\end"

  syntax Bool ::= trapped(TCell) [function, total, symbol(trapped)]
  rule trapped(<T> <k> trap _ </k> </T>) => true
  rule trapped(_) => false [owise]

  syntax Int ::= code(TCell) [function, symbol(code)]
  rule code(<T> <k> trap I </k> </T>) => I

  syntax String ::= kindOf(TCell) [function, total, symbol(kindOf)]
  rule kindOf(_) => "refusal"

  syntax Int ::= countOf(TCell) [function, symbol(countOf)]
  rule countOf(<T> <k> fail I </k> </T>) => I *Int 1000000000000000000000
  rule countOf(<T> <k> trap I </k> </T>) => 0 -Int I

  syntax Bool ::= isFail(TCell) [function, total, symbol(isFail)]
  rule isFail(T) => failed(T)

  syntax Stmt ::= pointOf(TCell) [function, symbol(pointOf)]
  rule pointOf(<T> <k> S </k> </T>) => S

  syntax Int ::= onlySeven(TCell) [function, symbol(onlySeven)]
  rule onlySeven(<T> <k> trap 7 </k> </T>) => 1
endmodule
"#;

/// A refused end's `reason` is the reason's document where its value is a string (a domain
/// value of the sort hooked `STRING.String`): the string itself, decoded from the term, so the
/// quote and the backslash `why` puts in it are characters of `reason`, and `reason_text` is its
/// K text as before. A reason of any other value (`code`'s `Int`) has no such document:
/// `reason` is null, and `reason_text` its K text.
#[test]
fn a_string_reason_is_its_document_and_any_other_reason_has_none() {
    let dir = scratch("reasons");
    write(&dir.join("reasons.k"), REASONS_K);
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "[spec]\nentry = \"reasons.k\"\nmain_module = \"REASONS\"\n\
             syntax_module = \"REASONS-SYNTAX\"\n\n\
             [[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \"why\"\n\n\
             [[end]]\nclass = \"refused\"\nfunction = \"trapped\"\nreason = \"code\"\n\n{}{}",
            program("fail", "fail 4"),
            program("trap", "trap 7"),
        ),
    );
    let (document, _) = coverage(&dir);
    let end = |id: &str| {
        let end = &program_row(&document, id)["ends"][0];
        json!([end["declared"], end["declared_by"], end["reason"], end["reason_text"]])
    };
    assert_eq!(
        end("fail"),
        json!(["refused", "failed", "KK-\"4\"\\end", "\"KK-\\\"4\\\"\\\\end\""]),
        "{document:#}"
    );
    assert_eq!(
        end("trap"),
        json!(["refused", "trapped", null, "7"]),
        "{document:#}"
    );
}

/// An end's facts are its fact functions' values where it holds, each by its name: a string is
/// the string (`kindOf`), an integer a JSON integer where every JSON reader reads it exactly
/// (`countOf` at `trap 7`, -7) and else the string of its digits (at `fail 4`, 4 * 10^21), a
/// Boolean a JSON Boolean (`isFail`), and any other value its K text (`pointOf`'s statement).
/// A fact that does not evaluate where its end holds (`onlySeven` at `trap 9`) is reported as
/// `{"undecided": why}` and leaves the class alone: a fact is reported, never compared, so it
/// decides nothing, its failure included. The program row's ticket at an incomplete end is its reason's document, the string,
/// as `reason` is. A fact function the definition does not declare is refused at admission, as a
/// reason's is.
#[test]
fn an_end_reports_its_facts_by_name() {
    let dir = scratch("facts");
    write(&dir.join("reasons.k"), REASONS_K);
    let manifest = |facts: &str| {
        format!(
            "[spec]\nentry = \"reasons.k\"\nmain_module = \"REASONS\"\n\
             syntax_module = \"REASONS-SYNTAX\"\n\n\
             [[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \"why\"\n\
             incomplete = true\n\
             facts = {{ kind = \"kindOf\", count = \"countOf\", failing = \"isFail\", \
             point = \"pointOf\" }}\n\n\
             [[end]]\nclass = \"refused\"\nfunction = \"trapped\"\nreason = \"code\"\n\
             facts = {facts}\n\n{}{}{}",
            program("fail", "fail 4"),
            program("trap", "trap 7"),
            program("trap9", "trap 9"),
        )
    };
    write(
        &dir.join("FLOW.toml"),
        &manifest("{ count = \"countOf\", failing = \"isFail\", seven = \"onlySeven\" }"),
    );
    let (document, _) = coverage(&dir);
    let row = |id: &str| program_row(&document, id);
    assert_eq!(
        row("fail")["ends"][0]["facts"],
        json!({"count": "4000000000000000000000", "failing": true, "kind": "refusal",
               "point": {"text": "fail 4"}}),
        "{document:#}"
    );
    assert_eq!(
        row("fail")["incomplete"],
        json!({"end": "failed", "ticket": "KK-\"4\"\\end"}),
        "{document:#}"
    );
    // The end summary says which refusal is a ticket: `failed` is declared incomplete, so its
    // end is no rejection of the program; `trapped` is not, so its end is one.
    assert_eq!(
        json!([row("fail")["ends"][0]["declared"], row("fail")["ends"][0]["incomplete"]]),
        json!(["refused", true]),
        "{document:#}"
    );
    assert_eq!(
        json!([row("trap")["ends"][0]["declared"], row("trap")["ends"][0]["incomplete"]]),
        json!(["refused", false]),
        "{document:#}"
    );
    assert_eq!(
        row("trap")["ends"][0]["facts"],
        json!({"count": -7, "failing": false, "seven": 1}),
        "{document:#}"
    );
    let trap9 = &row("trap9")["ends"][0];
    assert_eq!(trap9["declared"], "refused", "{document:#}");
    assert_eq!(trap9["facts"]["count"], -9, "{document:#}");
    assert!(
        trap9["facts"]["seven"]["undecided"].is_string(),
        "{document:#}"
    );

    write(
        &dir.join("FLOW.toml"),
        &manifest("{ count = \"noSuchFact\" }"),
    );
    let (document, status) = command(&dir, "check", CommandFiles::default(), &[]);
    assert_ne!(status, EXIT_YES, "{document:#}");
    assert_eq!(document["spec"]["stage"], "ends", "{document:#}");
    assert_eq!(document["spec"]["reason"], "unknown-function", "{document:#}");
    assert!(
        document["spec"]["detail"]
            .as_str()
            .is_some_and(|detail| detail.contains("end[1].facts.count `noSuchFact`")),
        "{document:#}"
    );
}

/// Admission refuses a declaration the definition does not hold, stage `ends`: an unknown label,
/// a constructor, a function of another arity, of a parameter that is not the configuration, an
/// end's function that is not `Bool`; and `[[end]]` in a flow a front end binds.
#[test]
fn a_declaration_the_definition_does_not_hold_is_refused() {
    let refused = |name: &str, end: &str| {
        let dir = flow(name, &format!("{end}\n{}", program("print", "print 3 ;")));
        let (document, status) = command(&dir, "check", CommandFiles::default(), &[]);
        assert_ne!(status, EXIT_YES, "{document:#}");
        let refusal = &document["spec"];
        (
            refusal["stage"].as_str().unwrap_or_default().to_owned(),
            refusal["reason"].as_str().unwrap_or_default().to_owned(),
            refusal["detail"].as_str().unwrap_or_default().to_owned(),
        )
    };
    let end = |class: &str, function: &str| {
        format!("[[end]]\nclass = \"{class}\"\nfunction = \"{function}\"\n")
    };
    let cases = [
        ("unknown", end("finished", "nowhere"), "unknown-function"),
        ("constructor", end("finished", "print"), "not-a-function"),
        ("arity", end("finished", "count"), "arity"),
        ("parameter", end("finished", "twice"), "parameter-sort"),
        ("result", end("refused", "why"), "result-sort"),
        (
            "reason",
            format!("{}reason = \"count\"\n", end("refused", "failed")),
            "arity",
        ),
    ];
    for (name, declaration, reason) in cases {
        let (stage, got, detail) = refused(name, &declaration);
        assert_eq!(
            (stage.as_str(), got.as_str()),
            ("ends", reason),
            "{name}: {detail}"
        );
    }

    // A flow a front end binds (krs) declares its ends in the front end: `[[end]]` is refused
    // before anything loads.
    let dir = scratch("bound");
    let file = kink_flow::ManifestFile::decode(
        &format!(
            "[spec]\nkrs = {{ package = \"p\", definition = \"main\" }}\n{ENDS}\n{}",
            program("print", "print 3 ;")
        ),
        &dir,
    )
    .unwrap();
    assert_eq!(file.ends.len(), 2);
    let manifest = file
        .bind(Some(kink_flow::manifest::SpecSection {
            entry: "ends.k".into(),
            main_module: "ENDS".into(),
            syntax_module: None,
            include_dirs: vec![".".into()],
            md_selector: "k".into(),
            assume_joined: Vec::new(),
        }))
        .unwrap();
    assert!(manifest.end_functions.is_empty());
    assert!(!manifest.declares_finished_end());
    let (record, admitted) = kink_flow::admit::admit_spec(&manifest);
    assert!(admitted.is_none());
    let refusal = record.refusal.unwrap();
    assert_eq!(
        (refusal.stage.as_str(), refusal.reason.as_str()),
        ("ends", "front-end-declares-ends"),
        "{}",
        refusal.detail
    );
}

/// A configuration of two top cells, `<k>` and `<out>`.
const TWO_K: &str = r#"
module TWO-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "fail" Int [symbol(fail)]
endmodule

module TWO
  imports TWO-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  configuration <k> $PGM:Stmt </k> <out> 0 </out>

  rule [run]: <k> print I ; => .K ... </k> <out> _ => I </out>

  syntax Bool ::= done(KCell, OutCell) [function, total, symbol(done)]
  rule done(<k> .K </k>, <out> I </out>) => I >Int 0
  rule done(_, _) => false [owise]

  syntax Bool ::= idle(KCell) [function, total, symbol(idle)]
  rule idle(_) => false
endmodule
"#;

/// Where the configuration has several top cells, a function of it takes each, in the order the
/// configuration declares them: `done(KCell, OutCell)` decides `print 3 ;` (finished) and
/// `fail 1` (a gap); a function of one of them is refused (`arity`).
#[test]
fn a_configuration_of_several_top_cells_is_its_cells_in_order() {
    let two = |name: &str, function: &str| {
        let dir = scratch(name);
        write(&dir.join("two.k"), TWO_K);
        write(
            &dir.join("FLOW.toml"),
            &format!(
                "[spec]\nentry = \"two.k\"\nmain_module = \"TWO\"\nsyntax_module = \
                 \"TWO-SYNTAX\"\n\n[[end]]\nclass = \"finished\"\nfunction = \"{function}\"\n\n{}{}",
                program("print", "print 3 ;"),
                program("fail", "fail 1")
            ),
        );
        dir
    };
    let (document, status) = coverage(&two("two", "done"));
    assert_eq!(
        declared(program_row(&document, "print")),
        json!(["finished", "done", null, null]),
        "{document:#}"
    );
    assert_eq!(
        declared(program_row(&document, "fail")),
        json!(["none", null, null, "undeclared-end"]),
        "{document:#}"
    );
    assert_eq!(status, EXIT_NO, "{document:#}");
    let (document, _) = coverage(&two("two-idle", "idle"));
    assert_eq!(document["spec"]["stage"], "ends", "{document:#}");
    assert_eq!(document["spec"]["reason"], "arity", "{document:#}");
    let detail = document["spec"]["detail"].as_str().unwrap();
    assert!(detail.contains("`idle(KCell, OutCell)`"), "{detail}");
}

/// The projection of the mutation row `row` named `name`.
#[track_caller]
fn projection<'r>(row: &'r Value, name: &str) -> &'r Value {
    row["projections"]
        .as_array()
        .unwrap_or_else(|| panic!("{row:#}"))
        .iter()
        .find(|entry| entry["name"] == name)
        .unwrap_or_else(|| panic!("{name}: {row:#}"))
}

/// The mutation row `id` of a run document.
#[track_caller]
fn mutation_row<'d>(document: &'d Value, id: &str) -> &'d Value {
    document["mutations"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("{id}: {document:#}"))
}

/// `admit` says of each candidate what the declared classes of its baseline's ends say: a
/// program that ends `finished` is accepted, one that ends `refused` or in a gap (the definition
/// declares a `finished` end) is rejected at its end.
#[test]
fn admit_reads_a_candidate_s_acceptance_by_the_declared_classes() {
    let dir = flow(
        "admit",
        &format!("{ENDS}\n{}", program("print", "print 3 ;")),
    );
    let candidate = |name: &str, text: &str| {
        let path = dir.join("cand").join(format!("{name}.toml"));
        write(&path, &format!("inputs = {{ PGM = \"{text}\" }}\n"));
        path.display().to_string()
    };
    let files = [
        candidate("print", "print 7 ;"),
        candidate("fail", "fail 2"),
        candidate("halt", "halt 1"),
    ];
    let args = files.iter().map(String::as_str).collect::<Vec<_>>();
    let (document, _) = command(&dir, "admit", CommandFiles::default(), &args);
    let outcomes = document["candidates"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .map(|row| json!([row["id"], row["outcome"], row["stage"]]))
        .collect::<Vec<_>>();
    assert_eq!(
        outcomes,
        [
            json!(["cand/print.toml", "accepted", null]),
            json!(["cand/fail.toml", "rejected", "end"]),
            json!(["cand/halt.toml", "rejected", "end"]),
        ],
        "{document:#}"
    );
}

/// An implementation of `ENDS_K`: its request appended to `requests.log`, then the answer
/// `print` for the program whose `PGM` input is `print 3 ;` (a request names no program), and
/// `fail` for any other.
fn implementation(name: &str, given: &str, views: &str, print: &str, fail: &str) -> String {
    let script = format!(
        "cat >> requests.log; echo >> requests.log; tail -n 1 requests.log | grep -qF \
         '\"PGM\":{{\"$text\":\"print 3 ;\"}}' && echo '{print}' || echo '{fail}'"
    );
    format!(
        "[[implementation]]\nname = \"{name}\"\n\
         given = \"{given}\"\ncommand = [\"sh\", \"-c\", {}]\nviews = [{views}]\n\n",
        toml::Value::String(script)
    )
}

/// `compare` runs on a K flow whose implementations are compared by acceptance alone: the
/// request's `inputs` are the program's K texts by configuration variable, the definition
/// accepts `print 3 ;` (`finished`) and rejects `fail 4` (`refused`, by `failed`), and an
/// answer's `refused` names a declared refused end by its function's K label. An implementation
/// given `start` needs the cell vocabulary a K flow has not: the command is refused
/// (`implementation`, `unsupported-front-end`), and `--only` another one runs, one with an end
/// view among them.
#[test]
fn compare_runs_on_a_k_flow_by_acceptance_alone() {
    const ACCEPTS: &str = "{ name = \"accepts\", kind = \"accepts\", required = true }";
    let implementations = [
        implementation(
            "agrees",
            "inputs",
            ACCEPTS,
            r#"{"end": "final", "readings": []}"#,
            r#"{"end": "rejected", "readings": [], "refused": {"end": "failed"}, "message": "fails"}"#,
        ),
        implementation(
            "lenient",
            "inputs",
            ACCEPTS,
            r#"{"end": "final", "readings": []}"#,
            r#"{"end": "final", "readings": [], "cells": {}}"#,
        ),
        implementation(
            "misnames",
            "inputs",
            ACCEPTS,
            r#"{"end": "final", "readings": []}"#,
            r#"{"end": "rejected", "readings": [], "refused": {"end": "done"}}"#,
        ),
    ]
    .concat();
    let programs = [program("print", "print 3 ;"), program("fail", "fail 4")].concat();
    let dir = flow("compare", &format!("{ENDS}\n{programs}{implementations}"));
    let (document, status) = command(&dir, "compare", CommandFiles::default(), &[]);
    assert!(document["refusal"].is_null(), "{document:#}");
    let verdict = |implementation: &str, program: &str| {
        let row = document["rows"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["implementation"] == implementation && row["program"] == program)
            .unwrap_or_else(|| panic!("{implementation} {program}: {document:#}"));
        json!([
            row["views"][0]["verdict"],
            row["views"][0]["refused"],
            row["failure"]["kind"]
        ])
    };
    assert_eq!(verdict("agrees", "print"), json!(["equal", null, null]));
    assert_eq!(
        verdict("agrees", "fail"),
        json!(["equal", {"end": "failed", "reason": null}, null]),
        "{document:#}"
    );
    assert_eq!(verdict("lenient", "print"), json!(["equal", null, null]));
    assert_eq!(verdict("lenient", "fail"), json!(["different", null, null]));
    assert_eq!(
        verdict("misnames", "fail"),
        json!([null, null, "malformed"])
    );
    // `misnames`' malformed answer leaves a required view without a verdict.
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    let requests = fs::read_to_string(dir.join("requests.log")).unwrap();
    let request: Value = serde_json::from_str(requests.lines().next().unwrap()).unwrap();
    assert_eq!(
        request,
        json!({"protocol": "kink-implementation/6",
               "inputs": {"PGM": {"$text": "print 3 ;"}}}),
        "{requests}"
    );

    // `start` needs the cell vocabulary; an end view does not.
    let mixed = flow(
        "compare-mixed",
        &format!(
            "{ENDS}\n{programs}{implementations}{}{}",
            implementation(
                "ends",
                "inputs",
                "{ name = \"end\", required = true }",
                r#"{"end": "final", "readings": [], "cells": {}}"#,
                r#"{"end": "final", "readings": [], "cells": {}}"#,
            ),
            implementation("starts", "start", ACCEPTS, "{}", "{}"),
        ),
    );
    let refusal = |args: &[&str]| {
        let (document, _) = command(&mixed, "compare", CommandFiles::default(), args);
        document["refusal"].clone()
    };
    let all = refusal(&[]);
    assert_eq!(
        (&all["stage"], &all["reason"]),
        (&json!("implementation"), &json!("unsupported-front-end")),
        "{all:#}"
    );
    assert!(
        all["detail"].as_str().unwrap().contains("`starts`"),
        "{all:#}"
    );
    assert!(refusal(&["--only", "ends"]).is_null());
    let starts = refusal(&["--only", "starts"]);
    assert_eq!(starts["reason"], "unsupported-front-end", "{starts:#}");
    assert!(
        starts["detail"].as_str().unwrap().contains("`start`"),
        "{starts:#}"
    );
    assert!(refusal(&["--only", "agrees"]).is_null());
}

/// `accept` runs `compare`'s comparison, so on a K flow it accepts the values of a snapshot view
/// of an `accepts` projection, which needs no cell vocabulary: one snapshot per case.
#[test]
fn accept_writes_an_acceptance_snapshot_on_a_k_flow() {
    let programs = [program("print", "print 3 ;"), program("fail", "fail 4")].concat();
    let dir = flow(
        "accept",
        &format!(
            "{ENDS}\n{programs}[[projection]]\nname = \"msg\"\nkind = \"accepts\"\n\
             relation = \"snapshot\"\n\n{}",
            implementation(
                "diag",
                "inputs",
                "{ projection = \"msg\" }",
                r#"{"end": "final", "readings": []}"#,
                r#"{"end": "rejected", "readings": [], "message": "fails"}"#,
            )
        ),
    );
    let (document, status) = command(
        &dir,
        "accept",
        CommandFiles::default(),
        &["--projection", "msg"],
    );
    assert!(document["refusal"].is_null(), "{document:#}");
    assert_eq!(status, EXIT_YES, "{document:#}");
    for case in ["print", "fail"] {
        assert!(
            dir.join("snapshots/msg").join(case).exists()
                || fs::read_dir(dir.join("snapshots/msg"))
                    .unwrap()
                    .any(|entry| entry
                        .unwrap()
                        .file_name()
                        .to_string_lossy()
                        .starts_with(case)),
            "{case}: {document:#}"
        );
    }
}

/// A K flow's declared ends and its cases' K-pattern expectations (`expect = { ends = [..] }`)
/// read one end each: the class beside the expectation's verdict. `print 3 ;` ends `finished`
/// and meets `<k> .K </k> <out> 3 </out>`; `fail 4` ends `refused` and does not meet
/// `<out> 4 </out>` (its `<out>` holds 0), which coverage's exit status reports (1).
#[test]
fn declared_ends_and_k_pattern_expectations_read_one_flow() {
    let dir = flow(
        "with-expectations",
        &format!("{ENDS}\n[[program]]\ncases = \"cases/*.toml\"\n"),
    );
    let case = |name: &str, text: &str, pattern: &str| {
        write(
            &dir.join("cases").join(format!("{name}.toml")),
            &format!("[inputs]\nPGM = \"{text}\"\n\n[expect]\nends = [\"{pattern}\"]\n"),
        );
    };
    case("print", "print 3 ;", "<k> .K </k> <out> 3 </out>");
    case("fail", "fail 4", "<out> 4 </out>");
    let (document, status) = coverage(&dir);
    let print = program_row(&document, "cases/print.toml");
    assert_eq!(
        declared(print),
        json!(["finished", "done", null, null]),
        "{document:#}"
    );
    assert_eq!(print["expectation"]["verdict"], "holds", "{document:#}");
    let fail = program_row(&document, "cases/fail.toml");
    assert_eq!(
        declared(fail),
        json!(["refused", "failed", "\"fail 4\"", null]),
        "{document:#}"
    );
    assert_eq!(
        fail["expectation"]["verdict"], "does-not-hold",
        "{document:#}"
    );
    assert_eq!(status, EXIT_NO, "{document:#}");
}

/// An implementation that answers by the file `mode` beside the flow: `ok`, the definition's
/// acceptance of `print` and `fail` (told apart by their `PGM` input, a request naming no
/// program); `unavailable`, that it is not set up on this host; `crash`, exit 1 on `fail`.
const MODED: &str = r#"req=$(cat); mode=$(cat mode)
case "$mode:$req" in
  unavailable:*) echo '{"end": "unavailable", "readings": [], "reason": "no toolchain\non this host"}' ;;
  crash:*'"$text":"fail 4"'*) exit 1 ;;
  *'"$text":"print 3 ;"'*) echo '{"end": "final", "readings": []}' ;;
  *) echo '{"end": "rejected", "readings": [], "refused": {"end": "failed"}, "message": "fails"}' ;;
esac"#;

/// An implementation of `ENDS_K`, the script `<name>.sh` beside the flow: its request appended
/// to `requests.log`, then the answer for the program's text (a request names no program):
/// `print` for `print 3 ;`, `fail` for any other.
fn scripted(dir: &Path, name: &str, views: &str, print: &str, fail: &str) -> String {
    let script = format!("{name}.sh");
    write(
        &dir.join(&script),
        &format!(
            "req=$(cat); printf '%s\\n' \"$req\" >> requests.log\ncase \"$req\" in\n  \
             *'\"$text\":\"print 3 ;\"'*) printf '%s\\n' '{print}' ;;\n  \
             *) printf '%s\\n' '{fail}' ;;\nesac\n"
        ),
    );
    format!(
        "[[implementation]]\nname = \"{name}\"\n\
         given = \"inputs\"\ncommand = [\"sh\", \"{script}\"]\nviews = [{views}]\n\n"
    )
}

/// The row of `implementation` on `program` in a compare document.
#[track_caller]
fn compare_row<'d>(document: &'d Value, implementation: &str, program: &str) -> &'d Value {
    document["rows"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["implementation"] == implementation && row["program"] == program)
        .unwrap_or_else(|| panic!("{implementation} {program}: {document:#}"))
}

/// A definition whose `todo N` the definition does not read yet: `defer` moves it to `later(N)`,
/// at which no rule applies and the end `unsupported`, declared incomplete, holds, its reason
/// `ticket` the work that would give the program a value (`KK-N`), blank for `todo 0`.
const SILENT_K: &str = r#"
module SILENT-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "fail" Int [symbol(fail)]
                | "todo" Int [symbol(todo)]
endmodule

module SILENT
  imports SILENT-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports STRING
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> </T>

  syntax KItem ::= later(Int) [symbol(later)]

  rule [run]: <k> print I ; => .K ... </k> <out> _ => I </out>
  rule [defer]: <k> todo I => later(I) ... </k>

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> _:OutCell </T>) => true
  rule done(_) => false [owise]

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> fail _ </k> _:OutCell </T>) => true
  rule failed(_) => false [owise]

  syntax String ::= why(TCell) [function, symbol(why)]
  rule why(<T> <k> fail I </k> _:OutCell </T>) => "fail " +String Int2String(I)

  syntax Bool ::= unsupported(TCell) [function, total, symbol(unsupported)]
  rule unsupported(<T> <k> later(_) </k> _:OutCell </T>) => true
  rule unsupported(_) => false [owise]

  syntax String ::= ticket(TCell) [function, symbol(ticket)]
  rule ticket(<T> <k> later(I) </k> _:OutCell </T>) => "KK-" +String Int2String(I)
    requires I >Int 0
  rule ticket(<T> <k> later(I) </k> _:OutCell </T>) => "" requires I <=Int 0
endmodule
"#;

/// An implementation of `SILENT_K`, the script `<name>.sh` beside the flow: its request appended
/// to `requests.log`, then, for the program whose text is the first of a pair of `answers`, the
/// answer the pair gives (a request names no program); `{"end": "final"}` for any other.
fn answering(dir: &Path, name: &str, views: &str, answers: &[(&str, &str)]) -> String {
    let script = format!("{name}.sh");
    let cases = answers
        .iter()
        .map(|(text, answer)| format!("  *'\"$text\":\"{text}\"'*) printf '%s\\n' '{answer}' ;;\n"))
        .collect::<String>();
    write(
        &dir.join(&script),
        &format!(
            "req=$(cat); printf '%s\\n' \"$req\" >> requests.log\ncase \"$req\" in\n{cases}  \
             *) printf '%s\\n' '{{\"end\": \"final\", \"readings\": []}}' ;;\nesac\n"
        ),
    );
    format!(
        "[[implementation]]\nname = \"{name}\"\n\
         given = \"inputs\"\ncommand = [\"sh\", \"{script}\"]\nviews = [{views}]\n\n"
    )
}

/// A rejection at the declared refused end `end`, with the K text `reason` where given.
fn rejection(end: &str, reason: Option<&str>) -> String {
    match reason {
        Some(reason) => format!(
            r#"{{"end": "rejected", "readings": [], "refused": {{"end": "{end}", "reason": {}}}}}"#,
            Value::String(reason.to_owned())
        ),
        None => format!(r#"{{"end": "rejected", "readings": [], "refused": {{"end": "{end}"}}}}"#),
    }
}

const SILENT_ENDS: &str = "[[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
                           [[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \"why\"\n\n\
                           [[end]]\nclass = \"refused\"\nfunction = \"unsupported\"\n\
                           reason = \"ticket\"\nincomplete = true\n";

/// The flow of `SILENT_K`: its ends, the programs `print` (`print 3 ;`, finished), `fail`
/// (`fail 4`, refused) and `todo` (`todo 7`, at the incomplete end, ticket `KK-7`), the
/// acceptance projection, `implementations`, and a check of the specification with each name of
/// `checked`.
fn silent_flow(name: &str, implementations: impl Fn(&Path) -> String, checked: &[&str]) -> PathBuf {
    let dir = scratch(name);
    write(&dir.join("silent.k"), SILENT_K);
    let programs = [
        program("print", "print 3 ;"),
        program("fail", "fail 4"),
        program("todo", "todo 7"),
    ]
    .concat();
    let checks = checked
        .iter()
        .map(|leg| {
            format!(
                "[[check]]\nname = \"with-{leg}\"\nprojection = \"accepts\"\n\
                 subjects = [\"specification\", \"{leg}\"]\n\n"
            )
        })
        .collect::<String>();
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "[spec]\nentry = \"silent.k\"\nmain_module = \"SILENT\"\n\
             syntax_module = \"SILENT-SYNTAX\"\n\n{SILENT_ENDS}\n{programs}\
             [[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n\n{}{checks}",
            implementations(&dir)
        ),
    );
    dir
}

/// A view on which a side ends at an end the flow declares incomplete compares nothing
/// (`compare/silence.rs`): the definition and `silent` both end at `unsupported` on `todo`
/// (`agree-incomplete`, whatever their tickets, each reported and neither compared), the
/// definition alone on `todo` against `answers`' final, and `answers` alone on `print` against the
/// definition's finished end (`incomplete`, naming the silent side): status 0, never `different`,
/// and no lock row records a ticket. The checks of the specification with each leg read the same
/// facts and agree with the views: a silent subject stands beside the classes, so those rows are
/// `inconclusive` (`too-few-answers`, status 0), never `does-not-hold`, and a real disagreement
/// (`answers` accepts `fail`) still is one. A rejection at the incomplete end with no reason, or a
/// blank one, is `malformed`.
#[test]
fn an_incomplete_end_is_silence_under_a_view_and_a_check() {
    const VIEW: &str = "{ projection = \"accepts\", required = true }";
    let dir = silent_flow(
        "silent-compare",
        |dir| {
            [
                answering(
                    dir,
                    "silent",
                    VIEW,
                    &[
                        ("fail 4", &rejection("failed", Some("\"fail 4\""))),
                        ("todo 7", &rejection("unsupported", Some("\"KK-other\""))),
                    ],
                ),
                answering(
                    dir,
                    "answers",
                    VIEW,
                    &[("print 3 ;", &rejection("unsupported", Some("\"KK-1\"")))],
                ),
            ]
            .concat()
        },
        &["silent", "answers"],
    );
    // A run of every implementation writes the lock (`--only` leaves it unwritten).
    let lock = dir.join("kink.lock");
    let (document, status) = command(
        &dir,
        "compare",
        CommandFiles::default(),
        &["--lock", lock.to_str().unwrap()],
    );
    assert!(document["refusal"].is_null(), "{document:#}");
    let view = |implementation: &str, program: &str| {
        let entry = &compare_row(&document, implementation, program)["views"][0];
        json!([entry["verdict"], entry["incomplete"], entry["status"]])
    };
    // Each side's ticket is its reason's document where the reason is a `String`: the
    // definition's `ticket`'s value, and the implementation's answer's reason read as a term.
    let (ticket, other) = ("KK-7", "KK-other");
    assert_eq!(
        view("silent", "todo"),
        json!(["agree-incomplete", {"definition": ticket, "implementation": other}, 0]),
        "{document:#}"
    );
    assert_eq!(
        view("answers", "todo"),
        json!(["incomplete", {"definition": ticket}, 0]),
        "{document:#}"
    );
    assert_eq!(
        view("answers", "print"),
        json!(["incomplete", {"implementation": "KK-1"}, 0]),
        "{document:#}"
    );
    assert_eq!(view("silent", "print")[0], "equal", "{document:#}");
    assert_eq!(view("silent", "fail")[0], "equal", "{document:#}");
    assert_eq!(view("answers", "fail")[0], "different", "{document:#}");
    let check = |name: &str, program: &str| {
        let row = document["checks"]
            .as_array()
            .unwrap_or_else(|| panic!("{document:#}"))
            .iter()
            .find(|row| row["check"] == name && row["program"] == program)
            .unwrap_or_else(|| panic!("{name} {program}: {document:#}"));
        let beside = row["beside"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|beside| json!([beside["subject"], beside["reason"]]))
            .collect::<Vec<_>>();
        json!([row["verdict"], row["reason"], beside, row["status"]])
    };
    let incomplete = |subject: &str| json!([subject, "incomplete"]);
    assert_eq!(
        check("with-silent", "todo"),
        json!([
            "inconclusive",
            "too-few-answers",
            [incomplete("specification"), incomplete("silent")],
            0
        ]),
        "{document:#}"
    );
    assert_eq!(
        check("with-answers", "todo"),
        json!([
            "inconclusive",
            "too-few-answers",
            [incomplete("specification")],
            0
        ]),
        "{document:#}"
    );
    assert_eq!(
        check("with-answers", "print"),
        json!([
            "inconclusive",
            "too-few-answers",
            [incomplete("answers")],
            0
        ]),
        "{document:#}"
    );
    assert_eq!(check("with-silent", "print")[0], "holds", "{document:#}");
    assert_eq!(
        check("with-answers", "fail")[0],
        "does-not-hold",
        "{document:#}"
    );
    // The one finding is `answers`' acceptance of `fail`, a real difference.
    assert_eq!(status, EXIT_NO, "{document:#}");
    assert_eq!(document["summary"]["verdicts"]["agree-incomplete"], 1);
    assert_eq!(document["summary"]["verdicts"]["incomplete"], 2);
    // A ticket is reported, never recorded: no lock row holds one.
    let recorded = fs::read_to_string(&lock).unwrap();
    assert!(recorded.contains("agree-incomplete"), "{recorded}");
    assert!(!recorded.contains("KK-"), "{recorded}");
    // The lock reads back: a second run finds the verdicts it records.
    let (locked, status) = command(
        &dir,
        "compare",
        CommandFiles::default(),
        &["--lock", lock.to_str().unwrap(), "--locked"],
    );
    assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");
    assert_eq!(status, EXIT_NO, "{locked:#}");

    // Two implementations that reject `todo 7` at the incomplete end with no ticket, added after
    // the lock run so that their failures move no lock.
    let flow = fs::read_to_string(dir.join("FLOW.toml")).unwrap();
    let unticketed = [
        answering(
            &dir,
            "unticketed",
            VIEW,
            &[("todo 7", &rejection("unsupported", None))],
        ),
        answering(
            &dir,
            "blank",
            VIEW,
            &[("todo 7", &rejection("unsupported", Some("\"\"")))],
        ),
    ]
    .concat();
    write(&dir.join("FLOW.toml"), &format!("{flow}\n{unticketed}"));
    for name in ["unticketed", "blank"] {
        let (document, status) =
            command(&dir, "compare", CommandFiles::default(), &["--only", name]);
        let row = compare_row(&document, name, "todo");
        assert_eq!(row["failure"]["kind"], "malformed", "{name}: {row:#}");
        assert!(
            row["failure"]["detail"]
                .as_str()
                .unwrap()
                .contains("`unsupported` is an end the flow declares incomplete"),
            "{name}: {row:#}"
        );
        assert_eq!(status, EXIT_UNASKED, "{name}: {document:#}");
    }
}

/// A program whose run ends at an end the flow declares incomplete covers nothing: its row names
/// the end and its ticket (`incomplete`), the rule only it fires (`defer`) stays open with the
/// program among those that touch it, and the summary counts it apart. A run whose incomplete end
/// gives a blank ticket is the finding `unticketed-end` (status 2), never a silence accepted.
#[test]
fn an_incomplete_end_covers_nothing() {
    let dir = silent_flow("silent-coverage", |_| String::new(), &[]);
    let (document, status) = coverage(&dir);
    assert!(document["refusal"].is_null(), "{document:#}");
    assert_eq!(
        program_row(&document, "todo")["incomplete"],
        json!({"end": "unsupported", "ticket": "KK-7"}),
        "{document:#}"
    );
    assert!(program_row(&document, "print").get("incomplete").is_none());
    let rule = |name: &str| {
        document["families"]["rules"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["id"] == format!("rule:SILENT.{name}"))
            .unwrap_or_else(|| panic!("{name}: {document:#}"))
            .clone()
    };
    assert_eq!(rule("run")["covered"], true, "{document:#}");
    assert_eq!(
        json!([rule("defer")["covered"], rule("defer")["touched_only_by"]]),
        json!([false, ["todo"]]),
        "{document:#}"
    );
    let target = document["targets"]
        .as_array()
        .unwrap()
        .iter()
        .find(|target| target["item"] == "rule:SILENT.defer")
        .unwrap_or_else(|| panic!("{document:#}"));
    assert!(
        target["text"]
            .as_str()
            .unwrap()
            .contains("todo touches it but ends at an end the flow declares incomplete"),
        "{target:#}"
    );
    assert_eq!(document["summary"]["incomplete"], 1, "{document:#}");
    assert_eq!(status, EXIT_YES, "{document:#}");

    // `todo 0`'s ticket is blank.
    let flow = fs::read_to_string(dir.join("FLOW.toml")).unwrap();
    write(
        &dir.join("FLOW.toml"),
        &format!("{flow}\n{}", program("blank", "todo 0")),
    );
    let (document, status) = coverage(&dir);
    let row = program_row(&document, "blank");
    assert_eq!(
        json!([row["incomplete"], row["declared_end"]["finding"]]),
        json!([{"end": "unsupported", "ticket": null}, "unticketed-end"]),
        "{document:#}"
    );
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
}

/// R14 (kc3): an end view of a K flow names K cells, and the
/// answer states each as K text, read as `[expect] ends` reads a pattern and compared with the
/// definition's end as the expectation matcher compares: `3` is `<out>`'s content (equal), `4` is
/// not (different, naming the cell and both texts), and a text that is no ground content of the
/// cell (a variable, one that opens another cell, a term of another sort, unstated) makes the
/// answer `malformed`. An inline view without `compare` compares every cell the answer states.
/// The end views of a program the definition refuses at every end are judged by acceptance, as
/// before. An end view of a snapshot projection is still refused.
#[test]
fn an_end_view_of_a_k_flow_compares_k_cells_as_k_text() {
    const OUT: &str = "{ name = \"out\", compare = [\"out\"], required = true }";
    const REJECTS: &str = r#"{"end": "rejected", "readings": [], "refused": {"end": "failed"}}"#;
    let programs = [program("print", "print 3 ;"), program("fail", "fail 4")].concat();
    let dir = scratch("k-cells");
    let cells =
        |out: &str| format!(r#"{{"end": "final", "readings": [], "cells": {{"out": {out}}}}}"#);
    let implementations = [
        scripted(&dir, "agrees", OUT, &cells("\"3\""), REJECTS),
        scripted(&dir, "differs", OUT, &cells("\"4\""), REJECTS),
        scripted(&dir, "variable", OUT, &cells("\"_\""), REJECTS),
        scripted(
            &dir,
            "escapes",
            OUT,
            &cells("\"3 </out> <k> .K </k> <out> 3\""),
            REJECTS,
        ),
        scripted(&dir, "sorted", OUT, &cells("\"\\\"three\\\"\""), REJECTS),
        scripted(
            &dir,
            "unstated",
            OUT,
            r#"{"end": "final", "readings": [], "cells": {}}"#,
            REJECTS,
        ),
        scripted(
            &dir,
            "inline",
            "{ name = \"end\", required = true }",
            r#"{"end": "final", "readings": [], "cells": {"out": "3", "k": ".K"}}"#,
            REJECTS,
        ),
    ]
    .concat();
    write(&dir.join("ends.k"), ENDS_K);
    write(
        &dir.join("FLOW.toml"),
        &format!("{SPEC}\n{ENDS}\n{programs}{implementations}"),
    );
    let (document, status) = command(&dir, "compare", CommandFiles::default(), &[]);
    assert!(document["refusal"].is_null(), "{document:#}");
    // A compare document names the baselines it judged against as a run document does: the
    // specification digest and the execution digest of the same flow are a baselines-only run's
    // (a8, 2026-12-03: each base pairs `run --baselines-only` with a compare over one cache).
    let (run, _) = command(&dir, "run", CommandFiles::default(), &["--baselines-only"]);
    assert!(
        document["spec"]["execution_digest"].is_object(),
        "{document:#}"
    );
    assert_eq!(
        (
            &document["spec"]["digest"],
            &document["spec"]["execution_digest"]
        ),
        (&run["spec"]["digest"], &run["spec"]["execution_digest"]),
        "{run:#}"
    );
    let view = |implementation: &str, program: &str| {
        let row = compare_row(&document, implementation, program);
        json!([
            row["views"][0]["verdict"],
            row["views"][0]["distance"],
            row["failure"]["kind"]
        ])
    };
    let one = json!({"differing_cells": 0, "compared_cells": 1});
    assert_eq!(
        view("agrees", "print"),
        json!(["equal", one, null]),
        "{:#}",
        compare_row(&document, "agrees", "print")
    );
    assert_eq!(view("agrees", "fail"), json!(["equal", null, null]));
    assert_eq!(
        view("differs", "print"),
        json!(["different", {"differing_cells": 1, "compared_cells": 1}, null])
    );
    assert_eq!(
        compare_row(&document, "differs", "print")["views"][0]["difference"],
        // The definition's end is a state the run's steps wrote, so it is one configuration
        // only under the count its path owes (k-rust INTEG9, T400-END): `one-value` by the
        // `functional-axiom` meaning, beside the start's reading.
        json!({"format": "kink-k-cell/1", "cell": "out", "definition": "3",
               "implementation": "4",
               "readings": {"definition": ["kk:t397-functional-attribute-alone#functional-axiom",
                                           "kk:t400-ctor-functional#one-value",
                                           "kk:t439-kompiled-start#initializer-value"],
                            "implementation": []}}),
        "{document:#}"
    );
    assert_eq!(
        view("inline", "print"),
        json!(["equal", {"differing_cells": 0, "compared_cells": 2}, null])
    );
    for (implementation, expected) in [
        (
            "variable",
            "`cells`: `out` does not read as the content of <out>: the text holds a variable",
        ),
        (
            "escapes",
            "`cells`: `out` does not read as the content of <out>: ",
        ),
        (
            "sorted",
            "`cells`: `out` does not read as the content of <out>: ",
        ),
        (
            "unstated",
            "`cells`: states no `out`, which the view `out` compares",
        ),
    ] {
        let row = compare_row(&document, implementation, "print");
        assert_eq!(
            row["failure"]["kind"], "malformed",
            "{implementation}: {row:#}"
        );
        assert!(
            row["failure"]["detail"]
                .as_str()
                .unwrap()
                .starts_with(expected),
            "{implementation}: {row:#}"
        );
    }
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    let requests = fs::read_to_string(dir.join("requests.log")).unwrap();
    let request: Value = serde_json::from_str(requests.lines().next().unwrap()).unwrap();
    assert!(request.get("program").is_none(), "{requests}");
    assert_eq!(request["protocol"], "kink-implementation/6", "{requests}");

    // Of a snapshot projection, an end view is still refused.
    let (name, declaration) = (
        "snapshot",
        format!(
            "[[projection]]\nname = \"outs\"\nrelation = \"snapshot\"\n\n{}",
            scripted(
                &dir,
                "snapshot",
                "{ projection = \"outs\" }",
                &cells("\"3\""),
                REJECTS
            )
        ),
    );
    write(
        &dir.join("FLOW.toml"),
        &format!("{SPEC}\n{ENDS}\n{programs}{declaration}"),
    );
    let (document, _) = command(&dir, "compare", CommandFiles::default(), &[]);
    let refusal = &document["refusal"];
    assert_eq!(
        (&refusal["stage"], &refusal["reason"]),
        (&json!("implementation"), &json!("unsupported-front-end")),
        "{name}: {document:#}"
    );
    assert!(
        refusal["detail"]
            .as_str()
            .unwrap()
            .contains(&format!("`{name}`")),
        "{name}: {document:#}"
    );
}

/// A definition with a sort of capitalised tokens, `Name`: `say N` puts the name `N` in `<out>`,
/// a cell of sort `Name`, and in `<log>`, a cell of sort `K`.
const TOKENS_K: &str = r#"
module TOKENS-SYNTAX
  syntax Name ::= r"[A-Z][a-zA-Z]*" [token]
  syntax Pgm ::= "say" Name
endmodule

module TOKENS
  imports TOKENS-SYNTAX
  configuration <k> $PGM:Pgm </k> <out> #token("Nobody", "Name") </out> <log> .K </log>
  rule <k> say N:Name => .K </k> <out> _ => N </out> <log> _ => N </log>
endmodule
"#;

/// R23: an answer's cell text is read as `[expect] ends` reads a pattern, so a capitalised name
/// where the name is also a token reads as a variable there: `Other` in `<out>` (of sort `Name`)
/// or in `<log>` (of sort `K`) is still `malformed`, and its detail now names the variable, its
/// place, its token and its cast. Written as a variable with its sort cast it is no ground
/// content either (`malformed`, the text holds a variable); written as the token it is read, and
/// compared: the run's own token is `equal`, another token `different`.
#[test]
fn an_answer_cell_spelled_as_a_token_is_malformed_naming_both_readings() {
    const VIEWS: &str = "{ name = \"out\", compare = [\"out\"] }, \
                         { name = \"log\", compare = [\"log\"] }";
    let dir = scratch("k-cell-tokens");
    let lbla = r#"#token(\"Lbla\", \"Name\")"#;
    let other = r#"#token(\"Other\", \"Name\")"#;
    let cells = |out: &str, log: &str| {
        format!(
            r#"{{"end": "final", "readings": [], "cells": {{"out": "{out}", "log": "{log}"}}}}"#
        )
    };
    let implementations = [
        ("bare", cells("Other", lbla)),
        ("bare-k", cells(lbla, "Other")),
        ("cast", cells("Other:Name", lbla)),
        ("token", cells(lbla, lbla)),
        ("other", cells(other, lbla)),
    ]
    .iter()
    .map(|(name, answer)| scripted(&dir, name, VIEWS, answer, answer))
    .collect::<String>();
    write(&dir.join("tokens.k"), TOKENS_K);
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "[spec]\nentry = \"tokens.k\"\nmain_module = \"TOKENS\"\nsyntax_module = \
             \"TOKENS-SYNTAX\"\n\n{}{implementations}",
            program("say", "say Lbla")
        ),
    );
    let (document, _) = command(&dir, "compare", CommandFiles::default(), &[]);
    assert!(document["refusal"].is_null(), "{document:#}");
    let shadowed = |cell: &str, place: &str| {
        format!(
            "`cells`: `{cell}` does not read as the content of <{cell}>: the pattern writes a \
             variable spelled as a token: `Other` stands at `{place}`, and `Other` is also a \
             token of `Name`: K reads it as a variable, which matches every `{place}`. Write \
             `#token(\"Other\", \"Name\")` for the token, or `Other:{place}` for a variable"
        )
    };
    for (implementation, expected) in [
        ("bare", shadowed("out", "Name")),
        ("bare-k", shadowed("log", "K")),
        (
            "cast",
            "`cells`: `out` does not read as the content of <out>: the text holds a variable"
                .to_owned(),
        ),
    ] {
        let row = compare_row(&document, implementation, "say");
        assert_eq!(
            row["failure"]["kind"], "malformed",
            "{implementation}: {row:#}"
        );
        let detail = row["failure"]["detail"].as_str().unwrap();
        assert!(detail.starts_with(&expected), "{implementation}: {detail}");
    }
    let verdicts = |implementation: &str| {
        let row = compare_row(&document, implementation, "say");
        assert!(row["failure"].is_null(), "{implementation}: {row:#}");
        row["views"]
            .as_array()
            .unwrap()
            .iter()
            .map(|view| view["verdict"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    assert_eq!(verdicts("token"), ["equal", "equal"]);
    assert_eq!(verdicts("other"), ["different", "equal"]);
}

/// An `exhausted` answer (kc3): the run spent the implementation's own budget, a
/// failure of kind `exhausted` with no verdict on any view (on `fail`, which the definition
/// rejects, no acceptance view is `different`), status 3 for a required view, cached under its key
/// like any answer (a second run reads it), and kept by the lock as a run without an answer is:
/// `--lock` leaves the recorded rows byte for byte, `--locked` is `undecided`, and `accept` gives
/// `not-accepted` with the failure's kind. The identity of two files is the digest of their
/// digests, in the order written, and refuses the command where one cannot be read.
#[test]
fn an_exhausted_answer_is_cached_and_decides_nothing() {
    let programs = [program("print", "print 3 ;"), program("fail", "fail 4")].concat();
    let dir = scratch("exhausted");
    let script = "req=$(cat); mode=$(cat mode)\ncase \"$mode:$req\" in\n  \
                  exhausted:*) printf '%s\\n' '{\"end\": \"exhausted\", \"readings\": [], \"reason\": \"out of \
                  fuel\"}' ;;\n  *'\"$text\":\"print 3 ;\"'*) printf '%s\\n' '{\"end\": \
                  \"final\", \"readings\": []}' ;;\n  *) printf '%s\\n' '{\"end\": \"rejected\", \"readings\": [], \"message\": \
                  \"fails\"}' ;;\nesac\n";
    write(&dir.join("impl.sh"), script);
    write(&dir.join("ends.k"), ENDS_K);
    write(&dir.join("pin"), "build 1\n");
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "{SPEC}\n{ENDS}\n{programs}[[projection]]\nname = \"default\"\n\n\
             [[projection]]\nname = \"msg\"\nkind = \"accepts\"\n\
             relation = \"snapshot\"\n\n[[implementation]]\nname = \"fuel\"\n\
             given = \"inputs\"\nidentity = {{ files = [\"mode\", \
             \"pin\"] }}\ncommand = [\"sh\", \"impl.sh\"]\nviews = [{{ name = \"accepts\", kind \
             = \"accepts\", required = true }}, {{ projection = \"msg\" }}]\n"
        ),
    );
    let mode = |mode: &str| write(&dir.join("mode"), mode);
    let lock = dir.join("kink.lock");
    let lock_arg = lock.to_str().unwrap().to_owned();
    let compare = |args: &[&str]| command(&dir, "compare", CommandFiles::default(), args);

    mode("ok");
    let (written, status) = compare(&["--lock", &lock_arg]);
    assert_eq!(status, EXIT_YES, "{written:#}");
    let identity = &written["implementations"][0]["identity"];
    let digest = |bytes: &[u8]| kink_patch::sha256(bytes).to_string();
    let files = json!([digest(b"ok"), digest(b"build 1\n")]);
    assert_eq!(
        identity,
        &json!({"files": ["mode", "pin"],
                "sha256": digest(kink_patch::canonical_json(&files).as_bytes())}),
        "{written:#}"
    );
    let (accepted, status) = command(
        &dir,
        "accept",
        CommandFiles::default(),
        &["--projection", "msg"],
    );
    assert_eq!(status, EXIT_YES, "{accepted:#}");
    let recorded = fs::read(&lock).unwrap();

    mode("exhausted");
    for cached in [false, true] {
        let (document, status) = compare(&[]);
        assert_eq!(status, EXIT_UNANSWERED, "{document:#}");
        for program in ["print", "fail"] {
            let row = compare_row(&document, "fuel", program);
            assert_eq!(
                row["failure"],
                json!({"kind": "exhausted", "detail": "out of fuel", "exit_code": null,
                       "stderr": null}),
                "{document:#}"
            );
            assert!(
                row["views"].as_array().is_none_or(Vec::is_empty),
                "{document:#}"
            );
            assert_eq!(row["cached"], cached, "{document:#}");
        }
        let text = kink_flow::compare::text(&document).unwrap();
        assert!(
            text.contains("fuel fail: exhausted: out of fuel\n"),
            "{text}"
        );
    }
    let (document, status) = compare(&["--lock", &lock_arg]);
    assert_eq!(status, EXIT_UNANSWERED, "{document:#}");
    assert_eq!(fs::read(&lock).unwrap(), recorded, "{document:#}");
    assert_eq!(
        document["lock"]["failed"][0]["failure"], "exhausted",
        "{document:#}"
    );
    let (locked, status) = compare(&["--lock", &lock_arg, "--locked"]);
    assert_eq!(status, EXIT_UNANSWERED, "{locked:#}");
    assert_eq!(locked["lock"]["status"], "undecided", "{locked:#}");
    let (accept, status) = command(
        &dir,
        "accept",
        CommandFiles::default(),
        &["--projection", "msg"],
    );
    assert_eq!(status, EXIT_UNANSWERED, "{accept:#}");
    for case in accept["cases"].as_array().unwrap() {
        assert_eq!(
            json!([case["outcome"], case["reason"]]),
            json!(["not-accepted", "exhausted"]),
            "{accept:#}"
        );
    }

    fs::remove_file(dir.join("pin")).unwrap();
    let (refused, status) = compare(&[]);
    assert_eq!(status, EXIT_UNASKED, "{refused:#}");
    assert_eq!(refused["refusal"]["reason"], "identity", "{refused:#}");
    assert!(
        refused["refusal"]["detail"]
            .as_str()
            .unwrap()
            .starts_with("implementation `fuel`: identity.files[1] `pin` cannot be read"),
        "{refused:#}"
    );
}

/// R14 (kc3): a K cell is compared as a term, not as text: `<seen>` holds a set, and an answer
/// that writes its elements in another order is equal; one with an element missing differs.
#[test]
fn a_k_cell_is_compared_up_to_the_structure_of_its_sort() {
    const SETS_K: &str = r#"
module SETS-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "add" Int ";" Stmt [symbol(add)]
                | "stop" [symbol(stop)]
endmodule

module SETS
  imports SETS-SYNTAX
  imports SET
  imports INT
  imports BOOL
  configuration <T> <k> $PGM:Stmt </k> <seen> .Set </seen> </T>

  rule [add]: <k> add I ; S => S </k> <seen> X => X SetItem(I) </seen>
endmodule
"#;
    let dir = scratch("k-cells-set");
    write(&dir.join("sets.k"), SETS_K);
    let view = "{ name = \"seen\", compare = [\"seen\"], required = true }";
    let answer = |seen: &str| {
        format!(r#"{{"end": "final", "readings": [], "cells": {{"seen": "{seen}"}}}}"#)
    };
    let implementations = [
        ("reordered", "SetItem(2) SetItem(1)"),
        ("ordered", "SetItem(1) SetItem(2)"),
        ("short", "SetItem(1)"),
    ]
    .map(|(name, seen)| {
        let script = format!("{name}.sh");
        write(
            &dir.join(&script),
            &format!("cat > /dev/null; printf '%s\\n' '{}'\n", answer(seen)),
        );
        format!(
            "[[implementation]]\nname = \"{name}\"\n\
             given = \"inputs\"\ncommand = [\"sh\", \"{script}\"]\nviews = [{view}]\n\n"
        )
    })
    .concat();
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "[spec]\nentry = \"sets.k\"\nmain_module = \"SETS\"\nsyntax_module = \
             \"SETS-SYNTAX\"\n\n{}{implementations}",
            program("two", "add 1 ; add 2 ; stop")
        ),
    );
    let (document, status) = command(&dir, "compare", CommandFiles::default(), &[]);
    assert!(document["refusal"].is_null(), "{document:#}");
    let verdict = |name: &str| compare_row(&document, name, "two")["views"][0]["verdict"].clone();
    assert_eq!(verdict("reordered"), "equal", "{document:#}");
    assert_eq!(verdict("ordered"), "equal", "{document:#}");
    assert_eq!(verdict("short"), "different", "{document:#}");
    assert_eq!(status, EXIT_NO, "{document:#}");
}

/// R19 (kc3): a `rejected` answer's `refused.reason` on a K flow is
/// K text, read as a ground term at the sort of the declared end's reason function (`why`, a
/// `String`) and compared by its canonical form with the definition's value at the end: `"fail 4"`
/// agrees, and the entry holds its canonical form; `"fail " +String "4"` differs, since an answer
/// states its reason's value and the comparison evaluates nothing (`unevaluated`, naming the
/// function); `"fail 5"` differs, naming both reasons; a text of another sort is `malformed`.
#[test]
fn a_refusal_s_reason_on_a_k_flow_is_compared_as_a_term() {
    const ACCEPTS: &str = "{ name = \"accepts\", kind = \"accepts\", required = true }";
    let programs = [program("print", "print 3 ;"), program("fail", "fail 4")].concat();
    let dir = scratch("k-reasons");
    let rejects = |reason: &str| {
        format!(
            r#"{{"end": "rejected", "readings": [], "refused": {{"end": "failed", "reason": {reason}}}}}"#
        )
    };
    let implementations = [
        ("same", r#""\"fail 4\"""#),
        ("respelled", r#""\"fail \" +String \"4\"""#),
        ("other", r#""\"fail 5\"""#),
        ("sorted", r#""4""#),
    ]
    .map(|(name, reason)| {
        scripted(
            &dir,
            name,
            ACCEPTS,
            r#"{"end": "final", "readings": []}"#,
            &rejects(reason),
        )
    })
    .concat();
    write(&dir.join("ends.k"), ENDS_K);
    write(
        &dir.join("FLOW.toml"),
        &format!("{SPEC}\n{ENDS}\n{programs}{implementations}"),
    );
    let (document, _) = command(&dir, "compare", CommandFiles::default(), &[]);
    assert!(document["refusal"].is_null(), "{document:#}");
    let entry = |name: &str| compare_row(&document, name, "fail")["views"][0].clone();
    let agreed = json!({"end": "failed", "reason": "\"fail 4\""});
    assert_eq!(
        json!([entry("same")["verdict"], entry("same")["refused"]]),
        json!(["equal", agreed]),
        "{document:#}"
    );
    assert_eq!(entry("respelled")["verdict"], "different", "{document:#}");
    assert!(
        entry("respelled")["difference"]["unevaluated"]
            .as_str()
            .is_some_and(|reason| reason.starts_with("unevaluated `_+String_")
                && reason.ends_with("` in the implementation's answer")),
        "{document:#}"
    );
    assert_eq!(entry("other")["verdict"], "different", "{document:#}");
    assert_eq!(
        entry("other")["difference"],
        json!({"format": "kink-k-refusal/1",
               "definition": {"class": "refused", "end": "failed", "reason": "\"fail 4\""},
               "implementation": {"class": "refused", "end": "failed", "reason": "\"fail 5\""},
               "readings": {"definition": ["kk:t439-kompiled-start#initializer-value"],
                            "implementation": []}}),
        "{document:#}"
    );
    let (name, expected) = (
        "sorted",
        "`refused`: `refused.reason` does not read as a ground term of `String`, the sort of `why`: ",
    );
    let row = compare_row(&document, name, "fail");
    assert_eq!(row["failure"]["kind"], "malformed", "{name}: {row:#}");
    assert!(
        row["failure"]["detail"]
            .as_str()
            .unwrap()
            .starts_with(expected),
        "{name}: {row:#}"
    );
}

/// R14 (kc3) on the shape vending's `till` has: a view naming a projection with `compare`, on a
/// flow whose ends leave the other cells out. A wrong cell is `different` (the pattern leaves out
/// every left-out cell, so its refutation is decided), a view naming a left-out cell is
/// `left-out`, a program with two ends is `several-ends`, and a cell of multiplicity `*` has no
/// one content (`unreadable`).
#[test]
fn an_end_view_of_a_projection_compares_k_cells_where_the_ends_leave_cells_out() {
    const TWO_K: &str = r#"
module TWO-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "pick" [symbol(pick)]
                | "put" Int [symbol(put)]
endmodule

module TWO
  imports TWO-SYNTAX
  imports INT
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> <seen> 0 </seen>
                  <items> <item multiplicity="*" type="Set"> 0 </item> </items> </T>

  rule [one]: <k> pick => .K </k> <out> _ => 1 </out>
  rule [two]: <k> pick => .K </k> <out> _ => 2 </out>
  rule [put]: <k> put I => .K </k> <out> _ => I </out> <seen> _ => I </seen>
endmodule
"#;
    let dir = scratch("k-cells-projection");
    write(&dir.join("two.k"), TWO_K);
    let views = "{ projection = \"outs\", required = true }, { name = \"seen\", compare = \
                 [\"seen\"] }, { projection = \"items\" }";
    let implementation = |name: &str, put: &str| {
        let script = format!("{name}.sh");
        write(
            &dir.join(&script),
            &format!(
                "req=$(cat)\ncase \"$req\" in\n  *'\"$text\":\"put 3\"'*) printf '%s\\n' '{put}' \
                 ;;\n  *) printf '%s\\n' '{{\"end\": \"final\", \"readings\": [], \"cells\": {{\"out\": \"1\", \
                 \"seen\": \"0\", \"item\": \"0\"}}}}' ;;\nesac\n"
            ),
        );
        format!(
            "[[implementation]]\nname = \"{name}\"\n\
             given = \"inputs\"\ncommand = [\"sh\", \"{script}\"]\nviews = [{views}]\n\n"
        )
    };
    let implementations = [
        implementation(
            "right",
            r#"{"end": "final", "readings": [], "cells": {"out": "3", "seen": "3", "item": "0"}}"#,
        ),
        implementation(
            "wrong",
            r#"{"end": "final", "readings": [], "cells": {"out": "4", "seen": "3", "item": "0"}}"#,
        ),
    ]
    .concat();
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "[spec]\nentry = \"two.k\"\nmain_module = \"TWO\"\nsyntax_module = \
             \"TWO-SYNTAX\"\n\n[[projection]]\nname = \"outs\"\ncompare = [\"out\"]\n\n\
             [[projection]]\nname = \"items\"\ncompare = [\"item\"]\n\n{}{}{implementations}",
            program("put", "put 3"),
            program("pick", "pick")
        ),
    );
    let (document, _) = command(&dir, "compare", CommandFiles::default(), &[]);
    assert!(document["refusal"].is_null(), "{document:#}");
    let entry = |name: &str, program: &str, view: usize| {
        let entry = &compare_row(&document, name, program)["views"][view];
        json!([entry["verdict"], entry["reason"]])
    };
    assert_eq!(
        entry("right", "put", 0),
        json!(["equal", null]),
        "{document:#}"
    );
    assert_eq!(
        entry("wrong", "put", 0),
        json!(["different", null]),
        "{document:#}"
    );
    assert_eq!(
        compare_row(&document, "wrong", "put")["views"][0]["difference"]["cell"],
        "out",
        "{document:#}"
    );
    assert_eq!(
        entry("right", "put", 1),
        json!(["not-compared", "left-out"]),
        "{document:#}"
    );
    assert_eq!(
        entry("right", "put", 2),
        json!(["not-compared", "unreadable"]),
        "{document:#}"
    );
    assert_eq!(
        entry("right", "pick", 0),
        json!(["not-compared", "several-ends"]),
        "{document:#}"
    );
}

/// R19 (kc3) where the definition's reason reads a cell the corpus's ends leave out (`seen`,
/// `unobservable`): the reason is not decided at the end, so an answer's reason is read (no
/// `malformed`) and decides nothing: the view is `not-compared` (`undecided`), its detail naming
/// the reason's evaluation, never `different`. Under the class rule the end's class is itself
/// undecided there.
///
/// A cell no projection compares is not left out of the ends a declared end is read on: an end's
/// class and reason are the definition's, functions of its observable cells, and an `accepts`
/// view compares the reason, not the cell. With `seen` observable but compared by no projection,
/// the reason is decided (`"seen 7"`), and the same answer (`"seen 8"`) is `different`, naming
/// both reasons, as it would be under a flow that also compared `seen`: what the other
/// projections compare does not change this view's verdict.
#[test]
fn a_reason_the_ends_leave_undecided_decides_nothing() {
    const SEEN_K: &str = r#"
module SEEN-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "fail" Int [symbol(fail)]
endmodule

module SEEN
  imports SEEN-SYNTAX
  imports INT
  imports BOOL
  imports STRING
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> <seen> 7 </seen> </T>

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> fail _ </k> _:OutCell _:SeenCell </T>) => true
  rule failed(_) => false [owise]

  syntax String ::= why(TCell) [function, symbol(why)]
  rule why(<T> _:KCell _:OutCell <seen> I </seen> </T>) => "seen " +String Int2String(I)
endmodule
"#;
    let flow = |name: &str, definition: &str| {
        let dir = scratch(name);
        write(&dir.join("seen.k"), definition);
        write(
            &dir.join("impl.sh"),
            "cat > /dev/null; printf '%s\\n' '{\"end\": \"rejected\", \"readings\": [], \"refused\": {\"end\": \
             \"failed\", \"reason\": \"\\\"seen 8\\\"\"}}'\n",
        );
        write(
            &dir.join("FLOW.toml"),
            &format!(
                "[spec]\nentry = \"seen.k\"\nmain_module = \"SEEN\"\nsyntax_module = \
                 \"SEEN-SYNTAX\"\n\n[[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \
                 \"why\"\n\n[[projection]]\nname = \"outs\"\ncompare = [\"k\", \"out\"]\n\n{}\
                 [[implementation]]\nname = \"left\"\ngiven = \
                 \"inputs\"\ncommand = [\"sh\", \"impl.sh\"]\nviews = [{{ name = \"accepts\", kind = \
                 \"accepts\", required = true }}]\n",
                program("fail", "fail 4")
            ),
        );
        command(&dir, "compare", CommandFiles::default(), &[])
    };

    let unobservable = SEEN_K.replace("<seen> 7 </seen>", "<seen unobservable=\"\"> 7 </seen>");
    let (document, status) = flow("k-reasons-left-out", &unobservable);
    assert!(document["refusal"].is_null(), "{document:#}");
    let row = compare_row(&document, "left", "fail");
    assert!(row["failure"].is_null(), "{row:#}");
    let entry = &row["views"][0];
    assert_eq!(
        json!([entry["verdict"], entry["reason"]]),
        json!(["not-compared", "undecided"]),
        "{row:#}"
    );
    assert!(
        entry["detail"].as_str().unwrap().contains("reason"),
        "{row:#}"
    );
    assert_eq!(status, EXIT_UNANSWERED, "{document:#}");

    let (document, status) = flow("k-reasons-uncompared", SEEN_K);
    assert!(document["refusal"].is_null(), "{document:#}");
    let row = compare_row(&document, "left", "fail");
    assert!(row["failure"].is_null(), "{row:#}");
    let entry = &row["views"][0];
    assert_eq!(entry["verdict"], "different", "{row:#}");
    assert_eq!(
        json!([
            entry["difference"]["definition"]["reason"],
            entry["difference"]["implementation"]["reason"]
        ]),
        json!(["\"seen 7\"", "\"seen 8\""]),
        "{row:#}"
    );
    assert_eq!(status, EXIT_NO, "{document:#}");
}

/// A declared end's function is evaluated under the decided readings, as the definition's run
/// is (kink `trust.md`, "What every verdict holds under"): at `add Ab Cd`'s end `<names>` holds
/// the set of two tokens of `Name`, a sort of tokens with no hook, which are two elements only
/// under kk:t440-hookless-token-dv's decided reading `distinct-elements`. `done`'s equation binds
/// the whole `<names>` cell, so it applies only where that set is shown to have a value: k-rust
/// withholds the step outside a reading scope, which left the class `undecided` ("the evaluation
/// leaves a condition"), and takes the decided reading inside one, as the run did to build the
/// set, so the end is `finished`.
#[test]
fn an_end_function_takes_the_decided_readings_the_run_takes() {
    const NAMES_K: &str = r#"
module NAMES-SYNTAX
  syntax Name ::= r"[A-Z][a-z]*" [token]
  syntax Stmt ::= "add" Name Name [symbol(add)]
endmodule

module NAMES
  imports NAMES-SYNTAX
  imports BASIC-K
  imports SET
  imports BOOL
  configuration <T> <k> $PGM:Stmt </k> <names> .Set </names> </T>

  rule [add]: <k> add A B => .K ... </k> <names> _ => SetItem(A) SetItem(B) </names>

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> _:NamesCell </T>) => true
  rule done(_) => false [owise]
endmodule
"#;
    let dir = scratch("k-ends-decided-readings");
    write(&dir.join("names.k"), NAMES_K);
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "[spec]\nentry = \"names.k\"\nmain_module = \"NAMES\"\nsyntax_module = \
             \"NAMES-SYNTAX\"\n\n[[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n{}",
            program("add", "add Ab Cd")
        ),
    );
    let (document, _) = coverage(&dir);
    let row = program_row(&document, "add");
    assert_eq!(
        json!([row["ends"][0]["declared"], row["ends"][0]["declared_by"]]),
        json!(["finished", "done"]),
        "{row:#}"
    );
}

/// R14 (kc3): an inline end view whose `compare` names no cell of the configuration is the
/// declaration's error, refused once the specification is admitted (`implementation`,
/// `declaration`), naming the cell and the declared cells: no answer is asked, none `malformed`.
#[test]
fn an_end_view_naming_an_undeclared_cell_is_refused() {
    let programs = program("print", "print 3 ;");
    let dir = scratch("k-cells-undeclared");
    let declaration = scripted(
        &dir,
        "typo",
        "{ name = \"out\", compare = [\"outt\"], required = true }",
        r#"{"end": "final", "readings": [], "cells": {"outt": "3"}}"#,
        r#"{"end": "final", "readings": [], "cells": {"outt": "3"}}"#,
    );
    write(&dir.join("ends.k"), ENDS_K);
    write(
        &dir.join("FLOW.toml"),
        &format!("{SPEC}\n{ENDS}\n{programs}{declaration}"),
    );
    let (document, status) = command(&dir, "compare", CommandFiles::default(), &[]);
    let refusal = &document["refusal"];
    assert_eq!(
        (&refusal["stage"], &refusal["reason"]),
        (&json!("implementation"), &json!("declaration")),
        "{document:#}"
    );
    assert_eq!(
        refusal["detail"],
        "implementation `typo`: views[0] `out`: `compare` names <outt>, which is no cell of the \
         configuration; name cells the configuration declares: <T>, <k>, <out>",
        "{document:#}"
    );
    assert!(!dir.join("requests.log").exists(), "{document:#}");
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
}

/// R19 (kc3): an `accepts` snapshot of an answer stores its refusal as kink read it, the
/// reason's canonical form as kink prints it, so an answer that respells the same reason (here
/// only its spacing) is `equal` to the snapshot `accept` wrote.
#[test]
fn an_acceptance_snapshot_stores_the_reason_as_kink_reads_it() {
    let programs = [program("print", "print 3 ;"), program("fail", "fail 4")].concat();
    let dir = scratch("k-reasons-snapshot");
    let declaration = |reason: &str| {
        scripted(
            &dir,
            "diag",
            "{ projection = \"msg\" }",
            r#"{"end": "final", "readings": []}"#,
            &format!(
                r#"{{"end": "rejected", "readings": [], "refused": {{"end": "failed", "reason": {reason}}}}}"#
            ),
        )
    };
    write(&dir.join("ends.k"), ENDS_K);
    let manifest = |declaration: String| {
        write(
            &dir.join("FLOW.toml"),
            &format!(
                "{SPEC}\n{ENDS}\n{programs}[[projection]]\nname = \"msg\"\nkind = \"accepts\"\n\
                 relation = \"snapshot\"\n\n{declaration}"
            ),
        );
    };
    manifest(declaration(r#""  \"fail 4\"  ""#));
    let (accepted, status) = command(
        &dir,
        "accept",
        CommandFiles::default(),
        &["--projection", "msg"],
    );
    assert_eq!(status, EXIT_YES, "{accepted:#}");
    let snapshot = fs::read_to_string(dir.join("snapshots/msg/fail.json"))
        .unwrap_or_else(|error| panic!("{error}: {accepted:#}"));
    assert!(snapshot.contains(r#""reason": "\"fail 4\"""#), "{snapshot}");
    manifest(declaration(r#""\"fail 4\"""#));
    let (document, _) = command(&dir, "compare", CommandFiles::default(), &[]);
    assert_eq!(
        compare_row(&document, "diag", "fail")["views"][0]["verdict"],
        "equal",
        "{document:#}"
    );
}

/// A definition where several declared refused ends hold at one end: `both N` is refused by
/// `failed` (reason `why`) and by `lost` (reason `lost_why`), two refusals of other ends and
/// other reasons; `twin N` by `failed` and by `gone`, whose reason function is `failed`'s and
/// whose reason there is the same value; `fail N` by `failed` alone.
const SEVERAL_K: &str = r#"
module SEVERAL-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "fail" Int [symbol(fail)]
                | "both" Int [symbol(both)]
                | "twin" Int [symbol(twin)]
endmodule

module SEVERAL
  imports SEVERAL-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports STRING
  configuration <T> <k> $PGM:Stmt </k> </T>

  rule [run]: <k> print _ ; => .K ... </k>

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> </T>) => true
  rule done(_) => false [owise]

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> fail _ </k> </T>) => true
  rule failed(<T> <k> both _ </k> </T>) => true
  rule failed(<T> <k> twin _ </k> </T>) => true
  rule failed(_) => false [owise]

  syntax Bool ::= lost(TCell) [function, total, symbol(lost)]
  rule lost(<T> <k> both _ </k> </T>) => true
  rule lost(_) => false [owise]

  syntax Bool ::= gone(TCell) [function, total, symbol(gone)]
  rule gone(<T> <k> twin _ </k> </T>) => true
  rule gone(_) => false [owise]

  syntax String ::= why(TCell) [function, symbol(why)]
  rule why(<T> <k> fail I </k> </T>) => "fail " +String Int2String(I)
  rule why(<T> <k> both I </k> </T>) => "both " +String Int2String(I)
  rule why(<T> <k> twin I </k> </T>) => "twin " +String Int2String(I)

  syntax String ::= lostWhy(TCell) [function, symbol(lost_why)]
  rule lostWhy(<T> <k> both I </k> </T>) => "lost " +String Int2String(I)
endmodule
"#;

/// An implementation of `SEVERAL_K`, the script `<name>.sh` beside the flow, answering `both`
/// for `both 1` and `fail` for any other program, with a view of the `accepts` projection.
fn several_subject(dir: &Path, name: &str, both: &str, fail: &str) -> String {
    let script = format!("{name}.sh");
    write(
        &dir.join(&script),
        &format!(
            "req=$(cat)\ncase \"$req\" in\n  *'\"$text\":\"both 1\"'*) printf '%s\\n' '{both}' \
             ;;\n  *) printf '%s\\n' '{fail}' ;;\nesac\n"
        ),
    );
    format!(
        "[[implementation]]\nname = \"{name}\"\ngiven = \"inputs\"\n\
         command = [\"sh\", \"{script}\"]\nviews = [{{ projection = \"accepts\", required = true \
         }}]\n\n"
    )
}

/// Where several declared refused ends hold at one end, the definition gives several refusals
/// there, and kink-flow reads them all, never the first in the order written: `both 1` (other
/// ends, other reasons) and `twin 2` (other ends, one reason: the end names the refusal) are
/// `several-ends`, each refusal in `declared_ends`, and no `declared_end` finding (the class is
/// `refused`), while `fail 4` is one refusal. `compare` judges acceptance by the class (every
/// end that holds rejects) and the refusal against the several: an answer that is one of them is
/// one answer against several (`not-compared`, `several-ends`), one that is none of them differs.
/// A `[[check]]` sets the specification beside the classes (`several-ends`).
#[test]
fn several_refused_ends_that_hold_at_one_end_are_several_ends() {
    let dir = scratch("several");
    write(&dir.join("several.k"), SEVERAL_K);
    let rejects = |end: &str, reason: Option<&str>| match reason {
        Some(reason) => format!(
            r#"{{"end": "rejected", "readings": [], "refused": {{"end": "{end}", "reason": "\"{reason}\""}}}}"#
        ),
        None => format!(r#"{{"end": "rejected", "readings": [], "refused": {{"end": "{end}"}}}}"#),
    };
    let fail = rejects("failed", Some("fail 4"));
    let subjects = [
        ("first", rejects("failed", Some("both 1"))),
        ("second", rejects("lost", Some("lost 1"))),
        ("unstated", rejects("lost", None)),
        ("reason", rejects("failed", Some("both 2"))),
        ("absent", rejects("gone", None)),
    ]
    .map(|(name, both)| several_subject(&dir, name, &both, &fail))
    .concat();
    let ends = "[[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
                [[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \"why\"\n\n\
                [[end]]\nclass = \"refused\"\nfunction = \"lost\"\nreason = \"lost_why\"\n\n\
                [[end]]\nclass = \"refused\"\nfunction = \"gone\"\nreason = \"why\"\n\n\
                [[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n\n";
    let programs = [
        program("both", "both 1"),
        program("twin", "twin 2"),
        program("fail", "fail 4"),
    ]
    .concat();
    let head = format!(
        "[spec]\nentry = \"several.k\"\nmain_module = \"SEVERAL\"\nsyntax_module = \
         \"SEVERAL-SYNTAX\"\n\n{ends}{programs}"
    );
    let several = |row: &Value| {
        let end = &row["ends"][0];
        json!([
            end["declared"],
            end["declared_by"],
            end["declared_ends"],
            row["declared_end"]
        ])
    };
    write(&dir.join("FLOW.toml"), &head);
    let (document, status) = coverage(&dir);
    assert_eq!(
        several(program_row(&document, "both")),
        json!(["several-ends", null,
               [{"declared_by": "failed", "reason": "both 1", "reason_text": "\"both 1\"", "incomplete": false},
                {"declared_by": "lost", "reason": "lost 1", "reason_text": "\"lost 1\"", "incomplete": false}],
               null]),
        "{document:#}"
    );
    assert_eq!(
        several(program_row(&document, "twin")),
        json!(["several-ends", null,
               [{"declared_by": "failed", "reason": "twin 2", "reason_text": "\"twin 2\"", "incomplete": false},
                {"declared_by": "gone", "reason": "twin 2", "reason_text": "\"twin 2\"", "incomplete": false}],
               null]),
        "{document:#}"
    );
    assert_eq!(
        declared(program_row(&document, "fail")),
        json!(["refused", "failed", "\"fail 4\"", null]),
        "{document:#}"
    );
    assert_eq!(status, EXIT_YES, "{document:#}");

    write(
        &dir.join("FLOW.toml"),
        &format!(
            "{head}{subjects}[[check]]\nname = \"acc\"\nprojection = \"accepts\"\nsubjects = \
             \"all\"\n"
        ),
    );
    let (document, _) = command(&dir, "compare", CommandFiles::default(), &[]);
    assert!(document["refusal"].is_null(), "{document:#}");
    let entry = |name: &str, program: &str| {
        let view = &compare_row(&document, name, program)["views"][0];
        json!([view["verdict"], view["reason"]])
    };
    for name in ["first", "second", "unstated"] {
        assert_eq!(
            entry(name, "both"),
            json!(["not-compared", "several-ends"]),
            "{name}: {document:#}"
        );
    }
    assert_eq!(
        entry("first", "fail"),
        json!(["equal", null]),
        "{document:#}"
    );
    let difference = |name: &str| compare_row(&document, name, "both")["views"][0].clone();
    assert_eq!(
        json!([
            difference("reason")["verdict"],
            difference("reason")["difference"]
        ]),
        json!(["different",
               {"format": "kink-k-refusal/1",
                "definition": {"class": "refused", "end": "failed", "reason": "\"both 1\""},
                "implementation": {"class": "refused", "end": "failed",
                                   "reason": "\"both 2\""},
               "readings": {"definition": ["kk:t439-kompiled-start#initializer-value"],
                            "implementation": []}}]),
        "{document:#}"
    );
    assert_eq!(
        json!([
            difference("absent")["verdict"],
            difference("absent")["difference"]
        ]),
        json!(["different",
               {"format": "kink-k-refusal/1",
                "definition": {"class": "several-ends", "end": ["failed", "lost"]},
                "implementation": {"class": "refused", "end": "gone"},
                "readings": {"definition": ["kk:t439-kompiled-start#initializer-value"],
                             "implementation": []}}]),
        "{document:#}"
    );
    let row = document["checks"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["check"] == "acc" && row["program"] == "both")
        .unwrap_or_else(|| panic!("{document:#}"));
    let beside = row["beside"]
        .as_array()
        .unwrap()
        .iter()
        .map(|beside| json!([beside["subject"], beside["reason"]]))
        .collect::<Vec<_>>();
    assert_eq!(
        beside,
        vec![json!(["specification", "several-ends"])],
        "{row:#}"
    );
}

/// A definition where several declared refused ends hold, some declared incomplete: `todo N` is
/// refused by `unsupported` (ticket `ticket`, `KK-N`, blank for `todo 0`) and by `pending`
/// (ticket `pending_ticket`, `PP-N`), both incomplete; `mixed N` by `failed` (reason `why`) and
/// by `unsupported`.
const PARTS_K: &str = r#"
module PARTS-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "todo" Int [symbol(todo)]
                | "mixed" Int [symbol(mixed)]
endmodule

module PARTS
  imports PARTS-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports STRING
  configuration <T> <k> $PGM:Stmt </k> </T>

  rule [run]: <k> print _ ; => .K ... </k>

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> </T>) => true
  rule done(_) => false [owise]

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> mixed _ </k> </T>) => true
  rule failed(_) => false [owise]

  syntax String ::= why(TCell) [function, symbol(why)]
  rule why(<T> <k> mixed I </k> </T>) => "mixed " +String Int2String(I)

  syntax Bool ::= unsupported(TCell) [function, total, symbol(unsupported)]
  rule unsupported(<T> <k> todo _ </k> </T>) => true
  rule unsupported(<T> <k> mixed _ </k> </T>) => true
  rule unsupported(_) => false [owise]

  syntax String ::= ticket(TCell) [function, symbol(ticket)]
  rule ticket(<T> <k> todo I </k> </T>) => "KK-" +String Int2String(I) requires I >Int 0
  rule ticket(<T> <k> todo I </k> </T>) => "" requires I <=Int 0
  rule ticket(<T> <k> mixed I </k> </T>) => "KK-" +String Int2String(I)

  syntax Bool ::= pending(TCell) [function, total, symbol(pending)]
  rule pending(<T> <k> todo _ </k> </T>) => true
  rule pending(_) => false [owise]

  syntax String ::= pendingTicket(TCell) [function, symbol(pending_ticket)]
  rule pendingTicket(<T> <k> todo I </k> </T>) => "PP-" +String Int2String(I)
endmodule
"#;

/// Several refusals at one end, each its end's own, under the rules of incomplete ends: `todo 7`,
/// whose refusals are all at incomplete ends, is an incomplete end (the row's `incomplete` names
/// the first, and a view compares nothing: the definition's tickets are both refusals'), while
/// `mixed 3`, one of whose refusals is at a complete end, is not; `todo 0`, whose `unsupported`
/// refusal gives a blank ticket, is the finding `unticketed-end`, as where it holds alone.
#[test]
fn several_refusals_at_incomplete_ends_follow_the_rules_of_incomplete_ends() {
    let dir = scratch("several-incomplete");
    write(&dir.join("parts.k"), PARTS_K);
    let ends = "[[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
                [[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \"why\"\n\n\
                [[end]]\nclass = \"refused\"\nfunction = \"unsupported\"\nreason = \"ticket\"\n\
                incomplete = true\n\n\
                [[end]]\nclass = \"refused\"\nfunction = \"pending\"\n\
                reason = \"pending_ticket\"\nincomplete = true\n\n\
                [[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n\n";
    let programs = [
        program("print", "print 3 ;"),
        program("todo", "todo 7"),
        program("mixed", "mixed 3"),
    ]
    .concat();
    let head = format!(
        "[spec]\nentry = \"parts.k\"\nmain_module = \"PARTS\"\nsyntax_module = \
         \"PARTS-SYNTAX\"\n\n{ends}{programs}"
    );
    write(&dir.join("FLOW.toml"), &head);
    let (document, status) = coverage(&dir);
    assert!(document["refusal"].is_null(), "{document:#}");
    let todo = program_row(&document, "todo");
    assert_eq!(
        json!([
            todo["ends"][0]["declared"],
            todo["incomplete"],
            todo["declared_end"]
        ]),
        json!(["several-ends", {"end": "unsupported", "ticket": "KK-7"}, null]),
        "{document:#}"
    );
    let mixed = program_row(&document, "mixed");
    assert_eq!(
        json!([
            mixed["ends"][0]["declared"],
            mixed.get("incomplete"),
            mixed["declared_end"]
        ]),
        json!(["several-ends", null, null]),
        "{document:#}"
    );
    assert_eq!(status, EXIT_YES, "{document:#}");

    const VIEW: &str = "{ projection = \"accepts\", required = true }";
    let answers = answering(&dir, "answers", VIEW, &[]);
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "{head}{answers}[[check]]\nname = \"acc\"\nprojection = \"accepts\"\nsubjects = \
             [\"specification\", \"answers\"]\n"
        ),
    );
    let (document, _) = command(&dir, "compare", CommandFiles::default(), &[]);
    assert!(document["refusal"].is_null(), "{document:#}");
    let entry = &compare_row(&document, "answers", "todo")["views"][0];
    assert_eq!(
        json!([entry["verdict"], entry["incomplete"], entry["status"]]),
        json!(["incomplete", {"definition": ["KK-7", "PP-7"]}, 0]),
        "{document:#}"
    );
    let entry = &compare_row(&document, "answers", "mixed")["views"][0];
    assert_eq!(entry["verdict"], "different", "{document:#}");
    let beside = |program: &str| {
        let row = document["checks"]
            .as_array()
            .unwrap_or_else(|| panic!("{document:#}"))
            .iter()
            .find(|row| row["check"] == "acc" && row["program"] == program)
            .unwrap_or_else(|| panic!("{document:#}"));
        row["beside"]
            .as_array()
            .unwrap()
            .iter()
            .map(|beside| json!([beside["subject"], beside["reason"]]))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        beside("todo"),
        vec![json!(["specification", "incomplete"])],
        "{document:#}"
    );
    assert_eq!(
        beside("mixed"),
        vec![json!(["specification", "several-ends"])],
        "{document:#}"
    );

    // `todo 0`'s `unsupported` ticket is blank.
    write(
        &dir.join("FLOW.toml"),
        &format!("{head}{}", program("blank", "todo 0")),
    );
    let (document, status) = coverage(&dir);
    let row = program_row(&document, "blank");
    assert_eq!(
        json!([
            row["ends"][0]["declared_ends"],
            row["incomplete"],
            row["declared_end"]["finding"]
        ]),
        json!([
            [{"declared_by": "unsupported", "reason": null, "reason_text": null, "incomplete": true},
             {"declared_by": "pending", "reason": "PP-0", "reason_text": "\"PP-0\"", "incomplete": true}],
            {"end": "unsupported", "ticket": null},
            "unticketed-end"
        ]),
        "{document:#}"
    );
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
}

mod kink_tier {
    use super::*;

    /// A ticket answer is never a kill (a8's ruling, 2026-12-01): a baseline that ends at an end
    /// the flow declares incomplete is no reference, so a difference from it kills nothing, and
    /// the program is unknown for the mutant, never silently dropped. `todo 7` ends at
    /// `unsupported`, declared incomplete (the definition gives it no value yet), and its case
    /// states no end; the mutant `todo-answers` gives it one, ending `finished` with `<out>` 7.
    /// `todo` stays in O, and kink-campaign's ticket rule makes its pair unknown: no other program
    /// reaches `defer`, so the row is `unknown` (not `survived`), its cause naming the ticket,
    /// under the default projection and under `accepts` alike. Value against value still kills:
    /// `print-more` changes what `print 3 ;` prints, and `print` kills it. The same ticket on both
    /// sides agrees: `todo-same` defers `todo 7` to `later(7 +Int 0)`, the same end at the same
    /// ticket `KK-7`, and every other program agrees, so it is `survived` (a8's ruling,
    /// 2026-12-01), under `accepts` too, which observes that both sides refuse `todo`; a survivor
    /// is a finding (`EXIT_NO`), which outranks the unknown. `todo-answers`' reason is
    /// `differs-only-at-tickets`: `todo`, its one undecided program, differs only at the ticket.
    #[test]
    #[ignore = "kink"]
    fn a_ticket_baseline_kills_nothing() {
        let dir = silent_flow("run-incomplete", |_| String::new(), &[]);
        let mutations = dir.join("MUTATIONS.toml");
        write(
            &mutations,
            "[[mutation]]\nid = \"todo-answers\"\nmisunderstanding = \"todo prints\"\n\n  \
             [[mutation.edit]]\n  rule = \"defer\"\n  find = \"later(I)\"\n  \
             replace = \"print I ;\"\n\n\
             [[mutation]]\nid = \"print-more\"\nmisunderstanding = \"print adds one\"\n\n  \
             [[mutation.edit]]\n  rule = \"run\"\n  find = \"_ => I\"\n  \
             replace = \"_ => I +Int 1\"\n\n\
             [[mutation]]\nid = \"todo-same\"\nmisunderstanding = \"todo defers the same\"\n\n  \
             [[mutation.edit]]\n  rule = \"defer\"\n  find = \"later(I)\"\n  \
             replace = \"later(I +Int 0)\"\n",
        );
        let (document, status) = command(
            &dir,
            "run",
            CommandFiles {
                mutations: Some(mutations.clone()),
                ..CommandFiles::default()
            },
            &[],
        );
        assert_eq!(
            program_row(&document, "todo")["incomplete"],
            json!({"end": "unsupported", "ticket": "KK-7"}),
            "{document:#}"
        );
        let row = mutation_row(&document, "todo-answers");
        assert_eq!(
            (&row["status"], &row["killer"]),
            (&json!("unknown"), &Value::Null),
            "{row:#}"
        );
        // Its only undecided program differs from it only at the ticket (rule (d)).
        assert_eq!(row["reason"], "differs-only-at-tickets", "{row:#}");
        assert!(
            row.to_string().contains("KK-7"),
            "the unknown names the ticket: {row:#}"
        );
        let accepts = projection(row, "accepts");
        assert_eq!(accepts["status"], "unknown", "{row:#}");
        assert!(accepts["killer"].is_null(), "{row:#}");
        let row = mutation_row(&document, "print-more");
        assert_eq!(
            (&row["status"], &row["killer"]),
            (&json!("killed"), &json!("print")),
            "{row:#}"
        );
        let row = mutation_row(&document, "todo-same");
        assert_eq!(
            (&row["status"], &row["killer"]),
            (&json!("survived"), &Value::Null),
            "{row:#}"
        );
        // `accepts` observes whether each side accepts: both refuse `todo` at the one ticket, so it
        // agrees there too (the ends record's `same_ticket`, `projected::at_same_ticket`).
        let accepts = projection(row, "accepts");
        assert_eq!(
            (&accepts["status"], &accepts["killer"]),
            (&json!("survived"), &Value::Null),
            "{row:#}"
        );
        // A survivor is a finding, which outranks an unknown (`exit_join`).
        assert_eq!(status, EXIT_NO, "{document:#}");
    }

    /// A ticket answer is never a kill, on the mutant's side too (a8's ruling, 2026-12-01): the
    /// mutant `print-defers` ends `print 3 ;` at `later(3)`, the end the flow declares incomplete
    /// (ticket `KK-3`), where the baseline gives a value (`finished`, `<out>` 3). The two differ,
    /// but the mutant answers with a placeholder, which shows nothing wrong with its semantics:
    /// `print` does not kill it, under the default projection or `accepts` (where a ticket is a
    /// `refused` end, so the acceptances would differ). `fail` agrees, and so does `todo`, whose
    /// run ends at the same ticket `KK-7` on both sides, so the row is `unknown` by `print` alone,
    /// its reason naming the ticket.
    #[test]
    #[ignore = "kink"]
    fn a_mutant_ticket_kills_nothing() {
        let dir = silent_flow("run-mutant-ticket", |_| String::new(), &[]);
        let mutations = dir.join("MUTATIONS.toml");
        write(
            &mutations,
            "[[mutation]]\nid = \"print-defers\"\nmisunderstanding = \"print defers\"\n\n  \
             [[mutation.edit]]\n  rule = \"run\"\n  find = \".K\"\n  replace = \"later(I)\"\n",
        );
        let (document, _) = command(
            &dir,
            "run",
            CommandFiles {
                mutations: Some(mutations.clone()),
                ..CommandFiles::default()
            },
            &[],
        );
        let row = mutation_row(&document, "print-defers");
        assert_eq!(
            (&row["status"], &row["killer"]),
            (&json!("unknown"), &Value::Null),
            "{row:#}"
        );
        assert!(
            row.to_string().contains("ticket"),
            "the unknown names the ticket: {row:#}"
        );
        let accepts = projection(row, "accepts");
        assert_eq!(accepts["status"], "unknown", "{row:#}");
        assert!(accepts["killer"].is_null(), "{row:#}");
    }

    /// The flow of `SILENT_K` over cases: `todo.toml` (`todo 7`, at the incomplete end) states
    /// `todo`, `print.toml` (`print 3 ;`) states `<out>` 3, and `waiver` is appended.
    fn ticket_flow(name: &str, todo: &str, waiver: &str) -> PathBuf {
        let dir = scratch(name);
        write(&dir.join("silent.k"), SILENT_K);
        write(
            &dir.join("FLOW.toml"),
            &format!(
                "[spec]\nentry = \"silent.k\"\nmain_module = \"SILENT\"\n\
                 syntax_module = \"SILENT-SYNTAX\"\n\n{SILENT_ENDS}\n\
                 [[program]]\ncases = \"cases/*.toml\"\n{waiver}"
            ),
        );
        write(
            &dir.join("cases/todo.toml"),
            &format!("[inputs]\nPGM = \"todo 7\"\n\n[expect]\nends = [{todo}]\n"),
        );
        write(
            &dir.join("cases/print.toml"),
            "[inputs]\nPGM = \"print 3 ;\"\n\n[expect]\nends = [{ cells = { out = \"3\" } }]\n",
        );
        dir
    }

    /// `todo 7`'s stated value: it prints 7 and ends.
    const PRINTS_SEVEN: &str = "{ cells = { k = \".K\", out = \"7\" } }";
    /// `todo 7`'s ticket, as the baseline reaches it.
    const AT_TICKET: &str = "{ cells = { k = \"later(7)\" } }";

    /// The flow's waiver of `todo.toml`'s expectation: the specification reaches the ticket.
    fn ticket_waiver() -> String {
        format!(
            "\n[[waiver]]\ncheck = \"expectation\"\nprogram = \"cases/todo.toml\"\n\
             cites = \"kk:t1-the-text\"\nreason = \"the definition gives todo no value yet\"\n\
             reaches = {{ ends = [{AT_TICKET}] }}\n"
        )
    }

    /// Three mutants of `defer`: `todo-fix` prints 7 (the stated value), `todo-wrong` prints 8
    /// (a value off it) and `todo-ticket` ends at the incomplete end with another ticket.
    const TODO_MUTANTS: &str = "[[mutation]]\nid = \"todo-fix\"\nmisunderstanding = \"todo prints\"\n\n  \
         [[mutation.edit]]\n  rule = \"defer\"\n  find = \"later(I)\"\n  replace = \"print I ;\"\n\n\
         [[mutation]]\nid = \"todo-wrong\"\nmisunderstanding = \"todo prints 8\"\n\n  \
         [[mutation.edit]]\n  rule = \"defer\"\n  find = \"later(I)\"\n  replace = \"print 8 ;\"\n\n\
         [[mutation]]\nid = \"todo-ticket\"\nmisunderstanding = \"todo defers the next\"\n\n  \
         [[mutation.edit]]\n  rule = \"defer\"\n  find = \"later(I)\"\n  \
         replace = \"later(I +Int 1)\"\n";

    /// [`SILENT_K`] with a rule `spin` that steps `todo I` to itself where `I` is negative, so
    /// never on `todo 7`: the baseline reaches `later(7)` alone, as under [`SILENT_K`].
    fn spinning_silent_k() -> String {
        let defer = "  rule [defer]: <k> todo I => later(I) ... </k>\n";
        assert!(SILENT_K.contains(defer));
        SILENT_K.replace(
            defer,
            &format!("{defer}  rule [spin]: <k> todo I => todo I ... </k> requires I <Int 0\n"),
        )
    }

    /// `todo-spins`, over [`spinning_silent_k`]: `todo I` prints 8, or steps to itself forever
    /// (`spin` applies to every `todo I`), so a mutant's run of `todo 7` reaches the end `<out>`
    /// 8 and never completes its ends.
    const SPINS: &str = "[[mutation]]\nid = \"todo-spins\"\nmisunderstanding = \"todo prints 8 or spins\"\n\n  \
         [[mutation.edit]]\n  rule = \"defer\"\n  find = \"later(I)\"\n  replace = \"print 8 ;\"\n\n  \
         [[mutation.edit]]\n  rule = \"spin\"\n  find = \"I <Int 0\"\n  replace = \"I >Int 0\"\n";

    /// `run` over `dir` with [`TODO_MUTANTS`]: each mutation's `(status, killer, waiver_fixes,
    /// waiver_undecided)`.
    fn todo_rows(dir: &Path) -> Value {
        let mutations = dir.join("MUTATIONS.toml");
        write(&mutations, TODO_MUTANTS);
        let (document, _) = command(
            dir,
            "run",
            CommandFiles {
                mutations: Some(mutations),
                ..CommandFiles::default()
            },
            &[],
        );
        assert_eq!(
            program_row(&document, "cases/todo.toml")["incomplete"],
            json!({"end": "unsupported", "ticket": "KK-7"}),
            "{document:#}"
        );
        let cell = |id: &str| {
            let row = mutation_row(&document, id);
            json!([
                row["status"],
                row["killer"],
                row.get("waiver_fixes"),
                row.get("waiver_undecided")
            ])
        };
        json!({
            "todo-fix": cell("todo-fix"),
            "todo-wrong": cell("todo-wrong"),
            "todo-ticket": cell("todo-ticket"),
        })
    }

    /// A baseline at a ticket kills by value only where its case states a value and the flow's
    /// waiver says the baseline reaches the ticket instead (a8's ruling, 2026-12-01; the waived
    /// program's kill, `search::waived`): the stated value is then the reference the baseline
    /// cannot be. `todo-wrong`'s 8 contradicts the stated 7, so `todo.toml` kills it;
    /// `todo-fix`'s 7 meets it, so it answers where the definition does not, a candidate fix
    /// (`waiver_fixes`), never a kill; `todo-ticket` answers with a ticket of its own, which is
    /// never a kill, whatever the stated value: undecided (`waiver_undecided`). Without the
    /// waiver the unmet expectation is a finding and kills nothing (the program is in no O: every
    /// row survives); where the case states the ticket itself (met), the stated end is no value,
    /// so nothing kills either, and the program, in O, is unknown for each mutant that changes
    /// it (kink-campaign's ticket rule): every row is `unknown`, not `survived`.
    #[test]
    #[ignore = "kink"]
    fn a_ticket_baseline_kills_by_value_only_against_a_stated_value() {
        let fixes = json!(["cases/todo.toml"]);
        let waived = todo_rows(&ticket_flow(
            "ticket-waived",
            PRINTS_SEVEN,
            &ticket_waiver(),
        ));
        assert_eq!(
            waived,
            json!({
                "todo-fix": ["survived", null, fixes, null],
                "todo-wrong": ["killed", "cases/todo.toml", null, null],
                "todo-ticket": ["survived", null, null, fixes],
            }),
            "{waived:#}"
        );
        for (name, todo, status) in [
            ("ticket-unwaived", PRINTS_SEVEN, "survived"),
            ("ticket-stated", AT_TICKET, "unknown"),
        ] {
            let rows = todo_rows(&ticket_flow(name, todo, ""));
            for id in ["todo-fix", "todo-wrong", "todo-ticket"] {
                assert_eq!(
                    rows[id],
                    json!([status, null, null, null]),
                    "{name} {id}: {rows:#}"
                );
            }
        }
    }

    /// A ticket baseline whose case states a value beside the ticket kills where that case
    /// refutes the mutant's answer, once the flow judges it by its ruling (`[ruled]`; KILLDOC,
    /// 2026-12-10): `todo.toml` states `<out>` 7 and the ticket `later(7)` it reaches, so its
    /// expectation holds with no waiver, and its list entry carries the producer's reason
    /// (`why`), which kink does not read. `todo-wrong`'s 8 is refuted, so `todo.toml` kills it;
    /// `todo-fix`'s 7 is accepted, a difference that kills nothing (`ruled_beside`);
    /// `todo-ticket`'s other ticket is refuted, a wrong answer by the case, so `todo.toml` kills
    /// it too (L5PREP5, 2026-12-10: the case names the tickets it accepts); and `todo-spins`
    /// (over [`spinning_silent_k`], whose `spin` never applies to the baseline's `todo 7`),
    /// which prints 8 or steps to itself forever, differs (its end `<out>` 8 is outside the
    /// baseline's complete set) but never completes its ends, so the case neither accepts nor
    /// refutes its answer: undecided (`ruled_undecided`), the row `unknown`, never `survived`. Unlisted, the program is in O and its baseline is no
    /// reference, so every mutant that changes it is `unknown`
    /// (`a_ticket_baseline_kills_by_value_only_against_a_stated_value`). Listed, the flow also
    /// declares an acceptance projection, under which the ruled program still counts (K016):
    /// `todo-fix`'s difference there is one the case cannot judge, so the projection is `unknown`.
    #[test]
    #[ignore = "kink"]
    fn a_ruled_ticket_baseline_kills_where_its_case_refutes_the_mutant() {
        let todo = json!(["cases/todo.toml"]);
        for listed in [false, true] {
            let (name, extra) = if listed {
                (
                    "ticket-ruled",
                    "\n[ruled]\nprograms = \"RULED.toml\"\n\n\
                     [[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n",
                )
            } else {
                ("ticket-ruled-unlisted", "")
            };
            let dir = ticket_flow(name, &format!("{PRINTS_SEVEN}, {AT_TICKET}"), extra);
            write(&dir.join("silent.k"), &spinning_silent_k());
            write(
                &dir.join("RULED.toml"),
                "source = \"a unit test's ruling\"\n\
                 programs = [{ program = \"cases/todo.toml\", why = \"ticket-value\" }]\n",
            );
            let mutations = dir.join("MUTATIONS.toml");
            write(&mutations, &format!("{TODO_MUTANTS}\n{SPINS}"));
            let (document, _) = command(
                &dir,
                "run",
                CommandFiles {
                    mutations: Some(mutations),
                    ..CommandFiles::default()
                },
                &[],
            );
            assert_eq!(
                program_row(&document, "cases/todo.toml")["incomplete"],
                json!({"end": "unsupported", "ticket": "KK-7"}),
                "{document:#}"
            );
            let cell = |id: &str| {
                let row = mutation_row(&document, id);
                json!([
                    row["status"],
                    row["killer"],
                    row.get("ruled_beside"),
                    row.get("ruled_undecided")
                ])
            };
            let rows = json!({
                "todo-fix": cell("todo-fix"),
                "todo-wrong": cell("todo-wrong"),
                "todo-ticket": cell("todo-ticket"),
                "todo-spins": cell("todo-spins"),
            });
            let want = if listed {
                json!({
                    "todo-fix": ["survived", null, todo, null],
                    "todo-wrong": ["killed", "cases/todo.toml", null, null],
                    "todo-ticket": ["killed", "cases/todo.toml", null, null],
                    "todo-spins": ["unknown", null, null, todo],
                })
            } else {
                json!({
                    "todo-fix": ["unknown", null, null, null],
                    "todo-wrong": ["unknown", null, null, null],
                    "todo-ticket": ["unknown", null, null, null],
                    "todo-spins": ["unknown", null, null, null],
                })
            };
            assert_eq!(rows, want, "{name}: {rows:#}");
            if listed {
                assert_eq!(
                    (&document["ruled"]["ruled"], &document["ruled"]["beside"]),
                    (
                        &json!(1),
                        &json!([{"mutation": "todo-fix", "program": "cases/todo.toml"}])
                    ),
                    "{document:#}"
                );
                // K016: under the acceptance projection the ruled program still counts.
                // `todo-fix` finishes where the baseline is refused at its ticket, a difference
                // the document cannot judge under an acceptance, and O (`print.toml`) agrees:
                // the projection is `unknown` (`ruled-undecided`), never `survived`.
                let accepts = mutation_row(&document, "todo-fix")["projections"]
                    .as_array()
                    .and_then(|projections| {
                        projections
                            .iter()
                            .find(|projection| projection["name"] == "accepts")
                    })
                    .cloned()
                    .unwrap_or_default();
                assert_eq!(
                    (&accepts["status"], &accepts["reason"]),
                    (&json!("unknown"), &json!("ruled-undecided")),
                    "{accepts:#}"
                );
            }
        }
    }

    /// Lazy `prune` reads a ruled program's cell as `--full` does (DEEPREVIEW K015, K020).
    /// `both-off` makes `print` print one more and `todo` print its argument: `print.toml` (in O)
    /// kills it, and so does `todo.toml`, ruled as `ticket-value`, whose document refutes the
    /// mutant's `<out>` 8. First-kill stops at `print.toml`, so lazy prune, judging it, asks
    /// `todo.toml`'s cell, which the waived phase over that program alone answers: a kill, as
    /// `--full`'s `killed_by` lists it, so `print.toml` is no sole discharger in either mode.
    #[test]
    #[ignore = "kink"]
    fn lazy_prune_reads_a_ruled_cell_as_full_does() {
        let dir = ticket_flow(
            "ticket-ruled-prune",
            &format!("{PRINTS_SEVEN}, {AT_TICKET}"),
            "\n[ruled]\nprograms = \"RULED.toml\"\n",
        );
        write(
            &dir.join("RULED.toml"),
            "source = \"a unit test's ruling\"\n\
             programs = [{ program = \"cases/todo.toml\", why = \"ticket-value\" }]\n",
        );
        let mutations = dir.join("MUTATIONS.toml");
        write(
            &mutations,
            "[[mutation]]\nid = \"both-off\"\nmisunderstanding = \"print adds one, todo prints\"\n\n  \
             [[mutation.edit]]\n  rule = \"run\"\n  find = \"_ => I\"\n  replace = \"_ => I +Int 1\"\n\n  \
             [[mutation.edit]]\n  rule = \"defer\"\n  find = \"later(I)\"\n  replace = \"print I ;\"\n",
        );
        let files = || CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        };
        let (run, _) = command(&dir, "run", files(), &["--full"]);
        assert_eq!(
            mutation_row(&run, "both-off")["killed_by"],
            json!(["cases/print.toml", "cases/todo.toml"]),
            "{run:#}"
        );
        let decisions = |document: &Value| {
            json!([
                document["redundant"],
                document["removable"]["cases"],
                document["kept"]
            ])
        };
        let (lazy, _) = command(&dir, "prune", files(), &[]);
        let (full, _) = command(&dir, "prune", files(), &["--full"]);
        assert!(lazy["redundant"].is_array(), "{lazy:#}");
        assert_eq!(decisions(&lazy), decisions(&full), "{lazy:#}\n{full:#}");
        let sole = |document: &Value| {
            document["kept"].as_array().into_iter().flatten().any(|kept| {
                kept["reasons"].as_array().into_iter().flatten().any(|reason| {
                    reason["reason"] == "sole-discharger" && reason["id"] == "both-off"
                })
            })
        };
        assert!(!sole(&lazy), "{lazy:#}");
    }

    /// A ruled program's cell whose run gave no answer keeps the row undecided (L5PREP5,
    /// 2026-12-10): `todo-loops` makes `todo 7` step to itself forever, so the mutant's run of
    /// `todo.toml`, ruled as `ticket-value`, reaches no end within the bound and its one cell is
    /// unknown, while `print.toml`, the one program of O, agrees. A document judges an answer, and
    /// the mutant gave none there, so nothing can be set beside the document: the row is
    /// `unknown`, the cell listed in `ruled_undecided`, never `survived`; the warm run, which
    /// reads the cell from the stores, says the same. Unlisted, `todo.toml` is in O at a ticket
    /// baseline, and the row is `unknown` too. `why-renamed` edits what neither baseline touched:
    /// pruning proves `print.toml` agrees, `todo.toml` (a ticket baseline, never pruned) runs and
    /// agrees, and an agreement of a ruled program is decided, so the row survives.
    #[test]
    #[ignore = "kink"]
    fn an_unknown_cell_of_a_ruled_program_keeps_its_row_undecided() {
        let todo = json!(["cases/todo.toml"]);
        let loops = "[[mutation]]\nid = \"todo-loops\"\nmisunderstanding = \"todo loops\"\n\n  \
             [[mutation.edit]]\n  rule = \"defer\"\n  find = \"later(I)\"\n  replace = \"todo I\"\n\n\
             [[mutation]]\nid = \"why-renamed\"\nmisunderstanding = \"a failure says failed\"\n\n  \
             [[mutation.edit]]\n  file = \"silent.k\"\n  find = \"=> \\\"fail \\\" +String\"\n  \
             replace = \"=> \\\"failed \\\" +String\"\n";
        for listed in [false, true] {
            let (name, extra) = if listed {
                ("ruled-loops", "\n[ruled]\nprograms = \"RULED.toml\"\n")
            } else {
                ("ruled-loops-unlisted", "")
            };
            let dir = ticket_flow(name, &format!("{PRINTS_SEVEN}, {AT_TICKET}"), extra);
            write(
                &dir.join("RULED.toml"),
                "source = \"a unit test's ruling\"\n\
                 programs = [{ program = \"cases/todo.toml\", why = \"ticket-value\" }]\n",
            );
            let mutations = dir.join("MUTATIONS.toml");
            write(&mutations, loops);
            for pass in ["cold", "warm"] {
                let (document, _) = command(
                    &dir,
                    "run",
                    CommandFiles {
                        mutations: Some(mutations.clone()),
                        ..CommandFiles::default()
                    },
                    &[],
                );
                let row = mutation_row(&document, "todo-loops");
                let cell = json!([
                    row["status"],
                    row["killer"],
                    row.get("ruled_beside"),
                    row.get("ruled_undecided")
                ]);
                let want = if listed {
                    json!(["unknown", null, null, todo])
                } else {
                    json!(["unknown", null, null, null])
                };
                assert_eq!(cell, want, "{name} {pass}: {row:#}");
                // A mutant whose edit neither program's baseline run touched (`why`, read only
                // at `fail`): agreement pruning proves `print.toml` agrees with no run (a ticket
                // baseline such as `todo.toml`'s is never pruned, so it runs and agrees), and an
                // agreement of the ruled program is decided, so the row survives, never
                // undecided.
                let row = mutation_row(&document, "why-renamed");
                assert_eq!(
                    json!([row["status"], row.get("ruled_undecided")]),
                    json!(["survived", null]),
                    "{name} {pass}: {row:#}"
                );
                if pass == "cold" {
                    let pruned = |program: &str| {
                        row["executed"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .find(|entry| entry["program"] == program)
                            .map(|entry| entry["pruned"] == true)
                    };
                    assert_eq!(
                        (pruned("cases/print.toml"), pruned("cases/todo.toml")),
                        (Some(true), Some(false)),
                        "{name}: {row:#}"
                    );
                }
            }
        }
    }

    /// A mutant's ticket kills where the program owes a value (a8's ruling Q30, 2026-12-09):
    /// the flow's `[owed]` list names `cases/print.toml`, whose case states `<out>` 3, which its
    /// baseline meets at a `finished` end, so it owes that value. `print-defers` ends `print 3 ;`
    /// at `later(3)`, the incomplete end (ticket `KK-3`): it gives no value where one is owed, so
    /// `print.toml` kills it, and the row and the document report the kill apart from kills by
    /// value (`owed`). The warm run decides it from tier 1 and reports it alike. Unlisted (an
    /// Outside or Unjudged program, whose list leaves it out), the same pair is `unknown`, as
    /// before the rule, and the cache of the owed run decides nothing there (the context names
    /// the programs that owe a value). A waived program owes nothing even where the list names
    /// it: its baseline misses the argued value, so a mutant's ticket there tells nothing
    /// (`todo-ticket` stays undecided, `waiver_undecided`), and the document names why.
    #[test]
    #[ignore = "kink"]
    fn a_mutant_ticket_kills_where_the_program_owes_a_value() {
        let owed_flow = |name: &str, listed: &[&str]| {
            let dir = ticket_flow(name, PRINTS_SEVEN, &ticket_waiver());
            let manifest = dir.join("FLOW.toml");
            let text = fs::read_to_string(&manifest).unwrap();
            write(&manifest, &format!("{text}\n[owed]\nprograms = \"OWED.toml\"\n"));
            let ids = listed
                .iter()
                .map(|id| format!("{id:?}"))
                .collect::<Vec<_>>()
                .join(", ");
            write(
                &dir.join("OWED.toml"),
                &format!("source = \"a unit test's boundary\"\nprograms = [{ids}]\n"),
            );
            dir
        };
        let mutations = |dir: &Path| {
            let path = dir.join("MUTATIONS.toml");
            write(
                &path,
                &format!(
                    "[[mutation]]\nid = \"print-defers\"\nmisunderstanding = \"print defers\"\n\n  \
                     [[mutation.edit]]\n  rule = \"run\"\n  find = \".K\"\n  \
                     replace = \"later(I)\"\n\n{TODO_MUTANTS}"
                ),
            );
            path
        };
        let run = |dir: &Path| {
            let (document, _) = command(
                dir,
                "run",
                CommandFiles {
                    mutations: Some(mutations(dir)),
                    ..CommandFiles::default()
                },
                &[],
            );
            document
        };
        let dir = owed_flow("owed", &["cases/print.toml", "cases/todo.toml"]);
        let document = run(&dir);
        let row = mutation_row(&document, "print-defers");
        assert_eq!(
            (&row["status"], &row["killer"], &row["owed"]),
            (
                &json!("killed"),
                &json!("cases/print.toml"),
                &json!({"killer": true, "programs": ["cases/print.toml"]})
            ),
            "{row:#}"
        );
        let entry = row["executed"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["program"] == "cases/print.toml")
            .unwrap();
        assert_eq!(
            entry["owed"],
            json!({"end": "unsupported", "ticket": "\"KK-3\""}),
            "{row:#}"
        );
        // The waived program owes nothing: `todo-ticket`'s ticket there stays undecided.
        let todo = mutation_row(&document, "todo-ticket");
        assert_eq!(
            json!([todo["status"], todo.get("waiver_undecided"), todo.get("owed")]),
            json!(["survived", ["cases/todo.toml"], null]),
            "{todo:#}"
        );
        let owed = &document["owed"];
        assert_eq!(
            json!([
                owed["programs"],
                owed["source"],
                owed["listed"],
                owed["owing"],
                owed["not_owing"][0]["program"],
                owed["kills"]
            ]),
            json!([
                "OWED.toml",
                "a unit test's boundary",
                2,
                1,
                "cases/todo.toml",
                {"count": 1, "by_killer": 1, "rows": [
                    {"id": "print-defers", "killer": true, "programs": ["cases/print.toml"]}
                ]}
            ]),
            "{owed:#}"
        );
        // Warm: tier 1 decides the kill, and reports it as the live run did.
        let warm = run(&dir);
        let row = mutation_row(&warm, "print-defers");
        assert_eq!(
            (&row["status"], &row["killer_source"], &row["owed"]),
            (
                &json!("killed"),
                &json!("outcome-cache"),
                &json!({"killer": true, "programs": ["cases/print.toml"]})
            ),
            "{row:#}"
        );
        // The same flow and cache, `print.toml` no longer listed: unknown, as before the rule.
        write(
            &dir.join("OWED.toml"),
            "source = \"a unit test's boundary\"\nprograms = [\"cases/todo.toml\"]\n",
        );
        let document = run(&dir);
        let row = mutation_row(&document, "print-defers");
        assert_eq!(
            (&row["status"], &row["killer"], row.get("owed")),
            (&json!("unknown"), &Value::Null, None),
            "{row:#}"
        );
        assert_eq!(document["owed"]["kills"]["count"], 0, "{document:#}");
    }

    /// `run` reads acceptance off the stop by the declared classes, with no `[stop]`: `print 3 ;`
    /// ends `finished`, so the baseline accepts it, and the rule mutant `print-fails` ends it at
    /// `fail 3`, `refused`, so the `accepts` projection kills it, which over a
    /// definition with no `finished` end is `unknown` (`no-finished-end`). The parse negative
    /// `print 3` (no `;`), which the specification rejects at parse, kills the grammar mutant that
    /// makes the `;` optional: its run alone ends `finished`, accepted (`mutant-accepts`,
    /// `killer_source` `alone`). With the `finished` end removed, both read the missing class:
    /// `unknown` (`no-finished-end`), with the cache of the first run at hand.
    #[test]
    #[ignore = "kink"]
    fn run_decides_acceptance_off_the_stop_by_the_declared_classes() {
        let dir = flow(
            "run",
            &format!(
                "{ENDS}\n{}{}[[program]]\nid = \"bad\"\ntext = \"print 3\"\n\
             expect = {{ rejected = \"parse\" }}\n\n\
             [[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n",
                program("print", "print 3 ;"),
                program("fail", "fail 4"),
            ),
        );
        let mutations = dir.join("MUTATIONS.toml");
        write(
            &mutations,
            "[[mutation]]\nid = \"print-fails\"\nmisunderstanding = \"print fails\"\n\n  \
         [[mutation.edit]]\n  rule = \"run\"\n  find = \".K\"\n  replace = \"fail I\"\n\n\
         [[mutation]]\nid = \"grammar\"\ngrammar = \"default\"\n",
        );
        let semicolon = "grammar/alternative-without-terminal/ENDS-SYNTAX/print/2";
        let files = || CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        };
        let (document, _) = command(
            &dir,
            "run",
            files(),
            &["--only", "print-fails", "--only", semicolon],
        );
        let rule = mutation_row(&document, "print-fails");
        let accepts = projection(rule, "accepts");
        assert_eq!(
            (&accepts["status"], &accepts["killer"]),
            (&json!("killed"), &json!("print")),
            "{rule:#}"
        );
        let grammar = mutation_row(&document, semicolon);
        let accepts = projection(grammar, "accepts");
        assert_eq!(
            (
                &accepts["status"],
                &accepts["killer"],
                &accepts["direction"]
            ),
            (&json!("killed"), &json!("bad"), &json!("mutant-accepts")),
            "{grammar:#}"
        );
        assert_eq!(grammar["killer_source"], "alone", "{grammar:#}");

        // The same flow and cache, its `finished` end removed: the declaration is in no key, and
        // every verdict that reads a class is judged again from the ends the stores keep. Both
        // verdicts read the missing class now: `print 3 ;` ends off the stop at no declared
        // `refused` end, on the baseline's side and on the grammar mutant's run alone.
        let manifest = dir.join("FLOW.toml");
        let text = fs::read_to_string(&manifest).unwrap();
        write(
            &manifest,
            &text.replace("[[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n", ""),
        );
        assert!(!fs::read_to_string(&manifest).unwrap().contains("\"done\""));
        let (document, _) = command(
            &dir,
            "run",
            files(),
            &["--only", "print-fails", "--only", semicolon],
        );
        for id in ["print-fails", semicolon] {
            let accepts = projection(mutation_row(&document, id), "accepts");
            assert_eq!(
                (&accepts["status"], &accepts["reason"]),
                (&json!("unknown"), &json!("no-finished-end")),
                "{id}: {document:#}"
            );
        }
    }

    /// Ends of both classes are `overlap` (`end-classes-overlap`, coverage exits 2); a class that
    /// depends on a cell the slot leaves out (`printed` reads `<out>`, which the only projection does
    /// not compare) is `undecided` (`end-undecided`), since the cell's content is not known there.
    #[test]
    #[ignore = "kink"]
    fn overlap_and_a_class_of_a_left_out_cell_are_findings() {
        let dir = flow("overlap", &format!("{ENDS}\n{}", program("both", "both")));
        let (document, status) = coverage(&dir);
        let both = program_row(&document, "both");
        assert_eq!(
            declared(both),
            json!(["overlap", null, null, "end-classes-overlap"]),
            "{document:#}"
        );
        assert_eq!(status, EXIT_UNASKED, "{document:#}");

        // A refused end whose reason function has no value there leaves the class undecided; a
        // function without `symbol(..)` is named by its generated label.
        let dir = flow(
            "silent",
            &format!(
                "[[end]]\nclass = \"refused\"\nfunction = \"failed\"\nreason = \"silent\"\n\n\
                 [[end]]\nclass = \"finished\"\nfunction = \"unlabelled(_)_ENDS_Bool_TCell\"\n\n{}",
                program("fail", "fail 4")
            ),
        );
        let (document, _) = coverage(&dir);
        let fail = program_row(&document, "fail");
        assert_eq!(fail["ends"][0]["declared"], "undecided", "{document:#}");
        let detail = fail["ends"][0]["declared_detail"].as_str().unwrap();
        assert!(
            detail.contains("`failed` holds, and the evaluation of its reason"),
            "{detail}"
        );
        // A refused end with no reason function states no reason: `reason_text` is null, not the
        // empty text, which a reason function could give.
        let unexplained = flow(
            "unexplained",
            &format!(
                "[[end]]\nclass = \"refused\"\nfunction = \"failed\"\n\n{}",
                program("fail", "fail 4")
            ),
        );
        let (unexplained, _) = coverage(&unexplained);
        let end = &program_row(&unexplained, "fail")["ends"][0];
        assert_eq!(
            (&end["declared"], end.get("reason"), end.get("reason_text")),
            (&json!("refused"), Some(&Value::Null), Some(&Value::Null)),
            "{unexplained:#}"
        );

        // A projection that compares only `<k>` leaves `<out>` out of the comparison slot, but
        // `<out>` is observable, so `printed` (which reads `<out>`) is still decided as `finished`
        // both live and on a cached re-run (via `observable_ends`).
        let dir = flow(
            "left-out",
            &format!(
                "[[end]]\nclass = \"finished\"\nfunction = \"printed\"\n\n\
                 [[projection]]\nname = \"computation\"\ncompare = [\"k\"]\n\n{}",
                program("print", "print 3 ;")
            ),
        );
        for _ in 0..2 {
            let (document, status) = coverage(&dir);
            assert_eq!(
                declared(program_row(&document, "print")),
                json!(["finished", "printed", null, null]),
                "{document:#}"
            );
            assert_eq!(status, EXIT_YES, "{document:#}");
        }

        // An explicitly `unobservable` cell is blanked in observable ends too, so a declared end
        // that depends on `<out unobservable="">` remains `undecided` (`end-undecided`).
        let unobs = scratch("left-out-unobservable");
        write(
            &unobs.join("ends.k"),
            &ENDS_K.replace("<out> 0 </out>", "<out unobservable=\"\"> 0 </out>"),
        );
        write(
            &unobs.join("FLOW.toml"),
            &format!(
                "{SPEC}\n[[end]]\nclass = \"finished\"\nfunction = \"printed\"\n\n\
                 [[projection]]\nname = \"computation\"\ncompare = [\"k\"]\n\n{}",
                program("print", "print 3 ;")
            ),
        );
        let (document, _) = coverage(&unobs);
        let print = program_row(&document, "print");
        assert_eq!(print["ends"][0]["declared"], "undecided", "{document:#}");
        assert_eq!(
            print["declared_end"]["finding"], "end-undecided",
            "{document:#}"
        );
        let detail = print["ends"][0]["declared_detail"].as_str().unwrap();
        assert!(detail.contains("`printed`"), "{detail}");
        assert!(detail.contains("unobservable"), "{detail}");

        // A class that does not depend on the uncompared cell is also decided.
        let dir = flow(
            "left-out-decided",
            &format!(
                "{ENDS}\n[[projection]]\nname = \"computation\"\ncompare = [\"k\"]\n\n{}",
                program("print", "print 3 ;")
            ),
        );
        let (document, _) = coverage(&dir);
        assert_eq!(
            declared(program_row(&document, "print")),
            json!(["finished", "done", null, null]),
            "{document:#}"
        );

        // Where the slot keeps `<out>`, the whole configuration decides it.
        let dir = flow(
            "whole",
            &format!(
                "[[end]]\nclass = \"finished\"\nfunction = \"printed\"\n\n{}",
                program("print", "print 3 ;")
            ),
        );
        let (document, status) = coverage(&dir);
        assert_eq!(
            declared(program_row(&document, "print")),
            json!(["finished", "printed", null, null]),
            "{document:#}"
        );
        assert_eq!(status, EXIT_YES, "{document:#}");
    }

    /// R11 (kc2): an answer `unavailable` is a failure of the run, kind
    /// `unavailable` with its reason as the detail, and no verdict: on `fail`, which the definition
    /// rejects, it has no view where a crash is `different`. It is never cached (the next run on a
    /// host that is set up answers), and `compare --lock`, `--locked` and `accept` treat it as they
    /// treat a command that cannot be started (`spawn`): the recorded rows stay byte for byte,
    /// `lock.failed` names each run, `--locked` exits as it does for `spawn`, and `accept` leaves the
    /// snapshot and gives `not-accepted` with the failure's kind.
    #[test]
    #[ignore = "kink"]
    fn an_unavailable_implementation_fails_as_one_that_cannot_start() {
        let programs = [program("print", "print 3 ;"), program("fail", "fail 4")].concat();
        let declaration = |command: &str| {
            format!(
                "[[implementation]]\nname = \"moded\"\ngiven = \"inputs\"\n\
                 identity = {{ file = \"mode\" }}\ncommand = {command}\n\
                 views = [{{ name = \"accepts\", kind = \"accepts\", required = true }}, \
                 {{ projection = \"msg\" }}]\n"
            )
        };
        let sh = format!(
            "[\"sh\", \"-c\", {}]",
            toml::Value::String(MODED.to_owned())
        );
        let manifest = |command: &str| {
            format!(
                "{ENDS}\n{programs}[[projection]]\nname = \"default\"\n\n\
                 [[projection]]\nname = \"msg\"\nkind = \"accepts\"\nrelation = \"snapshot\"\n\n{}",
                declaration(command)
            )
        };
        let dir = flow("unavailable", &manifest(&sh));
        let mode = |mode: &str| write(&dir.join("mode"), mode);
        let lock = dir.join("kink.lock");
        let lock_arg = lock.to_str().unwrap().to_owned();
        let compare = |args: &[&str]| command(&dir, "compare", CommandFiles::default(), args);
        let row = |document: &Value, program: &str| {
            document["rows"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["program"] == program)
                .unwrap_or_else(|| panic!("{program}: {document:#}"))
                .clone()
        };

        mode("ok");
        let (written, status) = compare(&["--lock", &lock_arg]);
        assert_eq!(status, EXIT_YES, "{written:#}");
        let (accepted, status) = command(
            &dir,
            "accept",
            CommandFiles::default(),
            &["--projection", "msg"],
        );
        assert_eq!(status, EXIT_YES, "{accepted:#}");
        let recorded = fs::read(&lock).unwrap();
        let snapshots = |dir: &Path| {
            let mut files = Vec::new();
            let mut pending = vec![dir.join("snapshots")];
            while let Some(path) = pending.pop() {
                for entry in fs::read_dir(&path).unwrap() {
                    let entry = entry.unwrap();
                    if entry.file_type().unwrap().is_dir() {
                        pending.push(entry.path());
                    } else {
                        files.push((entry.path(), fs::read(entry.path()).unwrap()));
                    }
                }
            }
            files.sort();
            files
        };
        let accepted_files = snapshots(&dir);
        assert_eq!(accepted_files.len(), 2, "{accepted:#}");

        // A crash on `fail` is `different` on the acceptance view.
        mode("crash");
        let (crashed, _) = compare(&[]);
        let fail = row(&crashed, "fail");
        assert_eq!(fail["failure"]["kind"], "exit", "{crashed:#}");
        assert_eq!(fail["views"][0]["verdict"], "different", "{crashed:#}");

        // `unavailable`: no verdict on either program, status 2, nothing cached.
        mode("unavailable");
        let (unavailable, status) = compare(&[]);
        assert_eq!(status, EXIT_UNASKED, "{unavailable:#}");
        for program in ["print", "fail"] {
            let row = row(&unavailable, program);
            assert_eq!(
                row["failure"],
                json!({"kind": "unavailable", "detail": "no toolchain\non this host",
                       "exit_code": null, "stderr": null}),
                "{unavailable:#}"
            );
            assert!(
                row["views"].as_array().is_none_or(Vec::is_empty),
                "{unavailable:#}"
            );
            assert_eq!(row["cached"], false, "{unavailable:#}");
        }
        assert_eq!(unavailable["summary"]["failures"], 2, "{unavailable:#}");
        let text = kink_flow::compare::text(&unavailable).unwrap();
        assert!(
            text.contains("moded fail: failed (unavailable): no toolchain on this host\n"),
            "{text}"
        );

        // The lock and accept, under `unavailable` and then under a command that cannot start.
        let settled = |dir: &Path| {
            let (document, status) = command(
                dir,
                "compare",
                CommandFiles::default(),
                &["--lock", &lock_arg],
            );
            assert_eq!(fs::read(&lock).unwrap(), recorded, "{document:#}");
            // A second run of the same request on the same identity: no answer was cached.
            for row in document["rows"].as_array().unwrap() {
                assert_eq!(row["cached"], false, "{document:#}");
            }
            let (locked, locked_status) = command(
                dir,
                "compare",
                CommandFiles::default(),
                &["--lock", &lock_arg, "--locked"],
            );
            let (accept, accept_status) = command(
                dir,
                "accept",
                CommandFiles::default(),
                &["--projection", "msg"],
            );
            assert_eq!(snapshots(dir), accepted_files, "{accept:#}");
            let reasons = accept["cases"]
                .as_array()
                .unwrap()
                .iter()
                .map(|case| json!([case["case"], case["outcome"], case["reason"]]))
                .collect::<Vec<_>>();
            (
                [status, locked_status, accept_status],
                [
                    document["lock"].clone(),
                    locked["lock"].clone(),
                    json!(reasons),
                ],
            )
        };
        let (statuses, values) = settled(&dir);
        write(
            &dir.join("FLOW.toml"),
            &format!("{SPEC}\n{}", manifest("[\"./absent\"]")),
        );
        let (spawn_statuses, spawn_values) = settled(&dir);
        assert_eq!(statuses, spawn_statuses, "{values:#?} {spawn_values:#?}");
        // `--lock` and `--locked` exit 2 (a required view's run failed; under `--locked` the
        // section is `undecided`, which the failure's status outranks), `accept` 3 (not accepted).
        assert_eq!(
            statuses,
            [EXIT_UNASKED, EXIT_UNASKED, EXIT_UNANSWERED],
            "{values:#?}"
        );
        assert_eq!(
            (&values[0]["status"], &values[1]["status"]),
            (&json!("unchanged"), &json!("undecided")),
            "{values:#?}"
        );
        let failed = |kind: &str| {
            json!([{"implementation": "moded", "program": "print", "failure": kind},
                   {"implementation": "moded", "program": "fail", "failure": kind}])
        };
        assert_eq!(values[0]["failed"], failed("unavailable"), "{values:#?}");
        assert_eq!(
            spawn_values[0]["failed"],
            failed("spawn"),
            "{spawn_values:#?}"
        );
        let without_failures = |value: &Value| {
            let mut value = value.clone();
            value["failed"] = Value::Null;
            value
        };
        for index in 0..2 {
            assert_eq!(
                without_failures(&values[index]),
                without_failures(&spawn_values[index]),
                "{values:#?} {spawn_values:#?}"
            );
        }
        let cases = |kind: &str| {
            json!([
                ["print", "not-accepted", kind],
                ["fail", "not-accepted", kind]
            ])
        };
        assert_eq!(values[2], cases("unavailable"), "{values:#?}");
        assert_eq!(spawn_values[2], cases("spawn"), "{spawn_values:#?}");
    }
}
