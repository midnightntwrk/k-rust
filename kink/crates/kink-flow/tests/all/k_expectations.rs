//! A K flow's expectations (`crate::expect::ends`): a case document's `[expect]` states the end as
//! K patterns over the final configuration, `ends = [...]`, written as a rule's left-hand side
//! and matched modulo the cells a pattern leaves out; the expectation is met when every end of the
//! baseline matches one of the patterns, unmet when some end matches none (`coverage` exits 1),
//! and inconclusive where whether an end matches is not decided (`coverage` exits 3).
//!
//! - met: one pattern, one of several, a pattern that omits cells, and each end of a run with two
//!   ends matching its own pattern;
//! - unmet: an end no pattern matches, also the one of two ends that matches none, and an end
//!   under `[stop]`, a stop leaf with successors;
//! - inconclusive: a `requires` on a partial function with no equation for the end's value, and a
//!   pattern stating a cell the second slot leaves out, where one omitting it is met;
//! - refused at admission: a pattern that does not parse (`inputs`/`expectation-value`), one
//!   whose set or map concatenation shares an element or a key (it has no value), and an
//!   expectation of a value (`inputs`/`typed-expectation`, pointing to `ends`), in `coverage` and
//!   `check` alike, and a pattern writing a capitalised name where the name is also a token
//!   (R23), at a cell of a token sort and at one of sort `K`, whose token and cast forms are read;
//! - `check` reads each expectation again from the records `coverage` wrote, with the same verdict.

use kink_flow::{
    FlowCommand, FlowManifest, FrontEnd, OutputFormat,
    cli::{CheckOptions, EXIT_NO, EXIT_UNANSWERED, EXIT_UNASKED, EXIT_YES, run_command},
    coverage::CoverageOptions,
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-k-expectations-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn on_stack<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap()
}

/// A definition with two cells beside `<k>`: `<steps>` counts the additions, and `<scratch>`,
/// which `unobservable` makes a cell the second slot leaves out where `scratch` says so. `choose`
/// ends in 1 or in 2; `odd` is a partial function with an equation for 1 only.
fn definition(scratch: &str) -> String {
    format!(
        "module ENDS-SYNTAX
  imports INT-SYNTAX
  syntax Exp ::= Int
               | \"choose\" [symbol(choose)]
               > Exp \"+\" Exp [left, strict, symbol(add)]
endmodule

module ENDS
  imports ENDS-SYNTAX
  imports INT
  imports BOOL
  configuration <k> $PGM:Exp </k> <steps> 0 </steps> <scratch{scratch}> 0 </scratch>
  syntax KResult ::= Int
  syntax Bool ::= odd(Int) [function]
  rule odd(1) => true
  rule [add]: <k> I1:Int + I2:Int => I1 +Int I2 ... </k>
              <steps> N => N +Int 1 </steps>
              <scratch> _ => 7 </scratch>
  rule [one]: choose => 1
  rule [two]: choose => 2
endmodule
"
    )
}

/// A K flow in a scratch directory `name`, over [`definition`] (`scratch` the `<scratch>` cell's
/// attributes), with `extra` appended to its manifest and each case `(file, text)` under `cases/`.
fn flow(name: &str, scratch_attributes: &str, extra: &str, cases: &[(&str, &str)]) -> PathBuf {
    let dir = scratch(name);
    write(&dir.join("ends.k"), &definition(scratch_attributes));
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\nsyntax_module = \"ENDS-SYNTAX\"\n\n\
             [[program]]\ncases = \"cases/*.toml\"\n{extra}"
        ),
    );
    for (file, text) in cases {
        write(&dir.join("cases").join(file), text);
    }
    dir
}

/// A case document of one case: the program `program` and the expectation `expect`.
fn case(program: &str, expect: &str) -> String {
    format!("[inputs]\nPGM = \"{program}\"\n\n[expect]\n{expect}\n")
}

fn manifest(dir: &Path) -> FlowManifest {
    FlowManifest::read(&dir.join("FLOW.toml")).unwrap()
}

/// The coverage document and exit status of the flow in `dir`.
fn coverage(dir: &Path) -> (Value, u8) {
    let manifest = manifest(dir);
    on_stack(move || {
        run_command(
            &manifest,
            &FlowCommand::Coverage {
                options: CoverageOptions::default(),
                output: OutputFormat::Json,
                progress: false,
            },
            &FrontEnd::default(),
        )
    })
}

/// The check document and exit status of the flow in `dir`.
fn check(dir: &Path) -> (Value, u8) {
    let manifest = manifest(dir);
    on_stack(move || {
        run_command(
            &manifest,
            &FlowCommand::Check(CheckOptions::default()),
            &FrontEnd::default(),
        )
    })
}

/// The row of program `id` in `document`.
fn row<'a>(document: &'a Value, id: &str) -> &'a Value {
    document["programs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("no row {id}: {document:#}"))
}

/// The expectation verdict of program `id` in `document`.
fn verdict<'a>(document: &'a Value, id: &str) -> &'a Value {
    &row(document, id)["expectation"]["verdict"]
}

/// Met: one pattern; one of several; a pattern that omits `<steps>` and one that states it; each
/// end of a run with two ends matching its own pattern. A flow whose expectations are all met
/// exits 0, and `check` reads the same verdicts from the records.
#[test]
fn an_expectation_every_end_matches_is_met() {
    let dir = flow(
        "holds",
        "",
        "",
        &[
            (
                "one.toml",
                &case("1 + 2", "ends = [\"<k> 3 </k> <steps> 1 </steps>\"]"),
            ),
            (
                "several.toml",
                &case("1 + 2", "ends = [\"<k> 4 </k>\", \"<k> 3 </k>\"]"),
            ),
            (
                "omitted.toml",
                &case("1 + 2 + 3", "ends = [\"<k> 6 </k>\"]"),
            ),
            (
                "variable.toml",
                &case(
                    "1 + 2 + 3",
                    "ends = [\"<k> I:Int </k> <steps> N </steps> requires I >Int N\"]",
                ),
            ),
            (
                "two-ends.toml",
                &case("choose", "ends = [\"<k> 2 </k>\", \"<k> 1 </k>\"]"),
            ),
        ],
    );
    let (document, status) = coverage(&dir);
    for id in [
        "cases/one.toml",
        "cases/several.toml",
        "cases/omitted.toml",
        "cases/variable.toml",
        "cases/two-ends.toml",
    ] {
        assert_eq!(verdict(&document, id), "holds", "{id}: {document:#}");
        assert_eq!(row(&document, id)["class"], "comparable", "{id}");
    }
    assert_eq!(
        row(&document, "cases/two-ends.toml")["ends"]
            .as_array()
            .map(Vec::len),
        Some(2),
        "{document:#}"
    );
    assert_eq!(status, EXIT_YES, "{document:#}");
    let (checked, status) = check(&dir);
    assert_eq!(status, EXIT_YES, "{checked:#}");
    for id in ["cases/one.toml", "cases/two-ends.toml"] {
        assert_eq!(verdict(&checked, id), "holds", "{id}: {checked:#}");
    }
}

/// Unmet: an end no pattern matches, with the difference naming the end and the patterns; the
/// one of two ends that matches none; `coverage` exits 1, and `check` gives the same verdict from
/// the records.
#[test]
fn an_end_no_pattern_matches_is_unmet() {
    let dir = flow(
        "does-not-hold",
        "",
        "",
        &[
            ("wrong.toml", &case("1 + 2", "ends = [\"<k> 4 </k>\"]")),
            ("met.toml", &case("1 + 2", "ends = [\"<k> 3 </k>\"]")),
            (
                "one-of-two.toml",
                &case("choose", "ends = [\"<k> 1 </k>\"]"),
            ),
        ],
    );
    let (document, status) = coverage(&dir);
    assert_eq!(status, EXIT_NO, "{document:#}");
    assert_eq!(
        verdict(&document, "cases/met.toml"),
        "holds",
        "{document:#}"
    );
    let wrong = &row(&document, "cases/wrong.toml")["expectation"];
    assert_eq!(wrong["verdict"], "does-not-hold", "{document:#}");
    assert_eq!(wrong["difference"]["format"], "kink-k-ends/1", "{wrong:#}");
    assert_eq!(wrong["difference"]["end"], 0, "{wrong:#}");
    // Beside its index, the end it failed on, printed on one line as kill evidence prints a
    // value.
    assert_eq!(
        wrong["difference"]["configuration"],
        serde_json::json!({
            "text": "<generatedTop> <k> 3 ~> .K </k> <steps> 1 </steps> <scratch> 7 </scratch> \
                     </generatedTop>",
            "rendering": "k",
            "truncated": false,
        }),
        "{wrong:#}"
    );
    assert_eq!(
        wrong["difference"]["ends"],
        serde_json::json!(["<k> 4 </k>"]),
        "{wrong:#}"
    );
    let two = &row(&document, "cases/one-of-two.toml");
    assert_eq!(two["expectation"]["verdict"], "does-not-hold", "{two:#}");
    // The end that fails is the one whose computation is 2, by its index in the row's `ends`.
    let end = usize::try_from(two["expectation"]["difference"]["end"].as_u64().unwrap()).unwrap();
    assert_eq!(two["ends"][end]["head"]["text"], "2", "{two:#}");
    assert_eq!(two["ends"][1 - end]["head"]["text"], "1", "{two:#}");
    // The text rendering counts the expectations' verdicts.
    let text = kink_flow::coverage::text(&document).unwrap();
    assert!(
        text.contains(
            "\nexpectations: 1 holds, 2 does-not-hold, 0 inconclusive; 0 programs state none\n"
        ),
        "{text}"
    );
    // `check` runs nothing, so its expectations decide no exit status.
    let (checked, status) = check(&dir);
    assert_eq!(status, EXIT_YES, "{checked:#}");
    assert_eq!(
        verdict(&checked, "cases/wrong.toml"),
        "does-not-hold",
        "{checked:#}"
    );
    // `check` checks against the record, and shows the same end.
    assert_eq!(
        row(&checked, "cases/wrong.toml")["expectation"]["difference"],
        wrong["difference"],
        "{checked:#}"
    );
}

/// Under `[stop]` an end is where the case's run ends as the corpus observes it: after the first
/// addition, a stop leaf from which the run would go on. The patterns are matched against that
/// configuration alone, so one that states it is met and one that states the run's own end is
/// unmet.
#[test]
fn an_end_at_a_stop_is_matched_as_it_is() {
    let dir = flow(
        "stop",
        "",
        "\n[stop]\nafter = [\"ENDS.add\"]\n",
        &[
            (
                "at-stop.toml",
                &case(
                    "1 + 2 + 3",
                    "ends = [\"<k> 3 ~> _ </k> <steps> 1 </steps>\"]",
                ),
            ),
            (
                "own-end.toml",
                &case("1 + 2 + 3", "ends = [\"<k> 6 </k>\"]"),
            ),
        ],
    );
    let (document, status) = coverage(&dir);
    assert_eq!(
        verdict(&document, "cases/at-stop.toml"),
        "holds",
        "{document:#}"
    );
    assert_eq!(
        verdict(&document, "cases/own-end.toml"),
        "does-not-hold",
        "{document:#}"
    );
    assert_eq!(status, EXIT_NO, "{document:#}");
}

/// Inconclusive: a `requires` on a partial function with no equation for the end's value is not
/// decided, as a query's match is not; `coverage` exits 3 where nothing is unmet.
#[test]
fn an_undecided_match_is_inconclusive() {
    let dir = flow(
        "undecided",
        "",
        "",
        &[
            (
                "partial.toml",
                &case("1 + 2", "ends = [\"<k> I:Int </k> requires odd(I)\"]"),
            ),
            ("met.toml", &case("1 + 2", "ends = [\"<k> 3 </k>\"]")),
        ],
    );
    let (document, status) = coverage(&dir);
    let partial = &row(&document, "cases/partial.toml")["expectation"];
    assert_eq!(partial["verdict"], "inconclusive", "{document:#}");
    assert!(
        partial["detail"]
            .as_str()
            .unwrap()
            .contains("whether `ends[0]` does is not decided"),
        "{partial:#}"
    );
    assert_eq!(
        verdict(&document, "cases/met.toml"),
        "holds",
        "{document:#}"
    );
    assert_eq!(status, EXIT_UNANSWERED, "{document:#}");
}

/// Where the second slot leaves `<scratch>` out, an end states nothing of its content: a pattern
/// that omits it and matches is met, whatever the content, and one that omits it but differs in
/// `<k>` is unmet (its frame matches any content of `<scratch>`, so the failure is at `<k>`), so
/// `coverage` exits 1; one that states the
/// cell's content is inconclusive, its detail naming the cell, also where `<k>` differs (no
/// failure of such a pattern is taken as a refutation).
#[test]
fn a_cell_the_ends_leave_out_is_refuted_only_where_no_pattern_states_it() {
    let dir = flow(
        "left-out",
        " unobservable=\"\"",
        "",
        &[
            ("omits.toml", &case("1 + 2", "ends = [\"<k> 3 </k>\"]")),
            ("differs.toml", &case("1 + 2", "ends = [\"<k> 4 </k>\"]")),
            (
                "states-differs.toml",
                &case("1 + 2", "ends = [\"<k> 4 </k> <scratch> 7 </scratch>\"]"),
            ),
            (
                "states.toml",
                &case("1 + 2", "ends = [\"<k> 3 </k> <scratch> 7 </scratch>\"]"),
            ),
        ],
    );
    let (document, status) = coverage(&dir);
    assert_eq!(
        document["result"]["not_compared"],
        serde_json::json!(["scratch"])
    );
    assert_eq!(
        verdict(&document, "cases/omits.toml"),
        "holds",
        "{document:#}"
    );
    let states = &row(&document, "cases/states.toml")["expectation"];
    assert_eq!(states["verdict"], "inconclusive", "{document:#}");
    assert!(
        states["detail"].as_str().unwrap().contains("<scratch>"),
        "{states:#}"
    );
    assert_eq!(
        verdict(&document, "cases/differs.toml"),
        "does-not-hold",
        "{document:#}"
    );
    // The unmet end is shown as it is recorded: the left-out cell's content is its placeholder,
    // never the variable the match put in its place.
    let shown = &row(&document, "cases/differs.toml")["expectation"]["difference"]["configuration"];
    let text = shown["text"].as_str().unwrap();
    assert!(
        text.contains("<k> 3 ~> .K </k>") && text.contains("#Top") && !text.contains("VarKinkEnd"),
        "{shown:#}"
    );
    assert_eq!(
        verdict(&document, "cases/states-differs.toml"),
        "inconclusive",
        "{document:#}"
    );
    assert_eq!(status, EXIT_NO, "{document:#}");
}

/// An expectation is in no key: changing a case's `ends` alone reruns nothing. The second
/// coverage serves the program's result record from the cache under the same digest, and checks
/// the new expectation against it.
#[test]
fn an_expectation_is_in_no_key() {
    let dir = flow(
        "no-key",
        "",
        "",
        &[("case.toml", &case("1 + 2", "ends = [\"<k> 3 </k>\"]"))],
    );
    let (before, status) = coverage(&dir);
    assert_eq!(status, EXIT_YES, "{before:#}");
    let before = row(&before, "cases/case.toml").clone();
    assert_eq!(before["expectation"]["verdict"], "holds", "{before:#}");
    write(
        &dir.join("cases/case.toml"),
        &case("1 + 2", "ends = [\"<k> 4 </k>\"]"),
    );
    let (after, status) = coverage(&dir);
    assert_eq!(status, EXIT_NO, "{after:#}");
    let after = row(&after, "cases/case.toml");
    assert_eq!(
        after["expectation"]["verdict"], "does-not-hold",
        "{after:#}"
    );
    assert_eq!(after["digest"], before["digest"], "{after:#}");
    assert_eq!(after["cached"], true, "{after:#}");
}

/// Refused at admission, in `coverage` and `check` alike: a pattern that does not parse
/// (`inputs`/`expectation-value`, naming the pattern), an `ends` that is no list of texts, and an
/// expectation of a value (`inputs`/`typed-expectation`, pointing to `ends`), and a pattern that
/// applies a function of the definition in its configuration, hooked (`+Int`) or not (`odd`),
/// since an expectation states an end as a value (a function in a `requires` is a condition, and
/// is admitted); a refused case's expectation is inconclusive.
#[test]
fn a_pattern_that_does_not_parse_refuses_the_case() {
    let dir = flow(
        "refused",
        "",
        "",
        &[
            (
                "parse.toml",
                &case("1 + 2", "ends = [\"<k> 3 </k>\", \"<k> 1 + </k>\"]"),
            ),
            ("form.toml", &case("1 + 2", "ends = \"<k> 3 </k>\"")),
            ("value.toml", &case("1 + 2", "halt = \"stuck\"")),
            ("met.toml", &case("1 + 2", "ends = [\"<k> 3 </k>\"]")),
            (
                "hooked.toml",
                &case("1 + 2", "ends = [\"<k> 3 </k>\", \"<k> 1 +Int 2 </k>\"]"),
            ),
            (
                "unhooked.toml",
                &case(
                    "1",
                    "ends = [\"<k> I:Int </k> <steps> 0 </steps> requires odd(I)\", \"<k> odd(1) </k>\"]",
                ),
            ),
        ],
    );
    let (document, _) = coverage(&dir);
    let (checked, _) = check(&dir);
    let cause = |document: &Value, id: &str| -> String {
        let row = row(document, id);
        row["cause"]
            .as_str()
            .or_else(|| row["detail"].as_str())
            .map(|text| {
                row["reason"].as_str().map_or_else(
                    || text.to_owned(),
                    |reason| format!("inputs/{reason}: {text}"),
                )
            })
            .unwrap_or_else(|| panic!("{id}: {row:#}"))
    };
    for document in [&document, &checked] {
        let parse = cause(document, "cases/parse.toml");
        assert!(
            parse.starts_with(
                "inputs/expectation-value: expect.ends[1]: the pattern does not lower"
            ),
            "{parse}"
        );
        let form = cause(document, "cases/form.toml");
        assert!(
            form.starts_with("inputs/expectation-value: expect.ends: expected an array"),
            "{form}"
        );
        let value = cause(document, "cases/value.toml");
        assert!(
            value.starts_with("inputs/typed-expectation: expect.halt:")
                && value.contains("ends = ["),
            "{value}"
        );
        for (id, function) in [
            ("cases/hooked.toml", "_+Int_"),
            ("cases/unhooked.toml", "odd"),
        ] {
            let refused = cause(document, id);
            assert!(
                refused.starts_with(&format!(
                    "inputs/expectation-value: expect.ends[1]: the pattern applies the function \
                     `{function}"
                )),
                "{refused}"
            );
        }
        for id in [
            "cases/parse.toml",
            "cases/form.toml",
            "cases/value.toml",
            "cases/hooked.toml",
            "cases/unhooked.toml",
        ] {
            assert_eq!(verdict(document, id), "inconclusive", "{id}: {document:#}");
        }
    }
    assert_eq!(
        verdict(&document, "cases/met.toml"),
        "holds",
        "{document:#}"
    );
}

/// A definition with a set cell, `<seen>`, which `add N` grows, and a map cell, `<env>`, which
/// `put K V` binds.
const BAGS_K: &str = r#"
module BAGS-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= "add" Int [symbol(add)]
               | "put" Int Int [symbol(put)]
endmodule

module BAGS
  imports BAGS-SYNTAX
  imports K-EQUAL
  imports SET
  imports MAP
  imports INT
  configuration <k> $PGM:Pgm </k> <seen> .Set </seen> <env> .Map </env>
  rule [add]: <k> add I => .K ... </k> <seen> S => S SetItem(I) </seen>
  rule [put]: <k> put A B => .K ... </k> <env> M => M [ A <- B ] </env>
endmodule
"#;

/// An expectation whose configuration writes a set or map concatenation two of whose operands
/// certainly share an element or a key states no end, since such a term has no value
/// (kk:t35-set-concat-overlap): it is refused at admission (`inputs`/`expectation-value`),
/// naming the concatenation and what its operands share, for a duplicate set element and a
/// duplicate map key alike. One written only in a `requires` is not refused for it, as a function
/// there is not, and the same patterns without the duplicate are met.
#[test]
fn an_expectation_whose_set_or_map_shares_an_element_is_refused() {
    let dir = scratch("no-value");
    write(&dir.join("bags.k"), BAGS_K);
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"bags.k\"\nmain_module = \"BAGS\"\nsyntax_module = \"BAGS-SYNTAX\"\n\n\
         [[program]]\ncases = \"cases/*.toml\"\n",
    );
    for (file, text) in [
        (
            "met.toml",
            case(
                "add 1",
                "ends = [\"<seen> SetItem(1) </seen> <env> .Map </env>\"]",
            ),
        ),
        (
            "set.toml",
            case(
                "add 1",
                "ends = [\"<seen> SetItem(1) </seen>\", \"<seen> SetItem(1) SetItem(1) </seen>\"]",
            ),
        ),
        (
            "map.toml",
            case("put 1 2", "ends = [\"<env> 1 |-> 2 1 |-> 3 </env>\"]"),
        ),
        (
            "requires.toml",
            case(
                "add 1",
                "ends = [\"<seen> S </seen> requires S =/=K SetItem(1) SetItem(1)\"]",
            ),
        ),
    ] {
        write(&dir.join("cases").join(file), &text);
    }
    let (document, _) = coverage(&dir);
    // As `refusal`, but a row that is not refused reads as empty rather than panicking.
    let cause = |id: &str| -> String {
        let row = row(&document, id);
        let text = row["cause"]
            .as_str()
            .or_else(|| row["detail"].as_str())
            .unwrap_or_default();
        row["reason"].as_str().map_or_else(
            || text.to_owned(),
            |reason| format!("inputs/{reason}: {text}"),
        )
    };
    for (id, refusal) in [
        (
            "cases/set.toml",
            "inputs/expectation-value: expect.ends[1]: the pattern's `_Set_` has two operands \
             that share `SetItem ( 1 )`, so it has no value",
        ),
        (
            "cases/map.toml",
            "inputs/expectation-value: expect.ends[0]: the pattern's `_Map_` has two operands \
             that share `1`, so it has no value",
        ),
    ] {
        let refused = cause(id);
        assert!(refused.starts_with(refusal), "{id}: {refused}");
        assert_eq!(verdict(&document, id), "inconclusive", "{id}: {document:#}");
    }
    assert_eq!(cause("cases/requires.toml"), "", "{document:#}");
    assert_ne!(
        row(&document, "cases/requires.toml")["class"],
        "refused",
        "{document:#}"
    );
    assert_eq!(
        verdict(&document, "cases/met.toml"),
        "holds",
        "{document:#}"
    );
}

/// A definition whose `go` ends in `nomodel(S)`, `S` a K set (the SET hook) of three strings,
/// built in the order `"c"`, `"a"`, `"b"`: kore.k's `nomodel` of a set of ids.
const NOMODEL_K: &str = r#"
module NOMODEL-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= "go" [symbol(go)]
endmodule

module NOMODEL
  imports NOMODEL-SYNTAX
  imports SET
  imports STRING
  syntax KItem ::= nomodel(Set) [symbol(nomodel)]
  configuration <k> $PGM:Pgm </k>
  rule [go]: <k> go => nomodel(SetItem("c") SetItem("a") SetItem("b")) ... </k>
endmodule
"#;

/// kink-SET-END-TEST: an expected end whose argument is a K set (`SetItem`, `_Set_`, `.Set`)
/// matches the baseline's end whatever order the expectation writes the elements in, since a
/// set is its elements: `"a" "b" "c"` and `"b" "c" "a"`, neither the order the rule builds nor,
/// for one of them, the order the baseline prints, both hold. A set with an element fewer, or
/// another element, does not, so the match reads the elements and not the shape.
#[test]
fn an_expected_set_matches_whatever_the_order_of_its_elements() {
    let dir = scratch("nomodel-set");
    write(&dir.join("nomodel.k"), NOMODEL_K);
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"nomodel.k\"\nmain_module = \"NOMODEL\"\n\
         syntax_module = \"NOMODEL-SYNTAX\"\n\n[[program]]\ncases = \"cases/*.toml\"\n",
    );
    for (file, set) in [
        (
            "abc.toml",
            r#"SetItem(\"a\") SetItem(\"b\") SetItem(\"c\")"#,
        ),
        (
            "bca.toml",
            r#"SetItem(\"b\") SetItem(\"c\") SetItem(\"a\")"#,
        ),
        ("ab.toml", r#"SetItem(\"a\") SetItem(\"b\")"#),
        (
            "abd.toml",
            r#"SetItem(\"a\") SetItem(\"b\") SetItem(\"d\")"#,
        ),
    ] {
        write(
            &dir.join("cases").join(file),
            &case("go", &format!("ends = [\"<k> nomodel({set}) </k>\"]")),
        );
    }
    let (document, _) = coverage(&dir);
    for (id, holds) in [
        ("cases/abc.toml", "holds"),
        ("cases/bca.toml", "holds"),
        ("cases/ab.toml", "does-not-hold"),
        ("cases/abd.toml", "does-not-hold"),
    ] {
        assert_eq!(verdict(&document, id), holds, "{id}: {document:#}");
    }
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

/// A K flow in a scratch directory `name` over [`TOKENS_K`], each case `(file, text)` under
/// `cases/`.
fn tokens_flow(name: &str, cases: &[(&str, &str)]) -> PathBuf {
    let dir = scratch(name);
    write(&dir.join("tokens.k"), TOKENS_K);
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"tokens.k\"\nmain_module = \"TOKENS\"\nsyntax_module = \
         \"TOKENS-SYNTAX\"\n\n[[program]]\ncases = \"cases/*.toml\"\n",
    );
    for (file, text) in cases {
        write(&dir.join("cases").join(file), text);
    }
    dir
}

/// The refusal of the program row `id`, `inputs/REASON: DETAIL`, as coverage (`cause`) and check
/// (`detail`) write it.
fn refusal(document: &Value, id: &str) -> String {
    let row = row(document, id);
    row["cause"]
        .as_str()
        .or_else(|| row["detail"].as_str())
        .map(|text| {
            row["reason"].as_str().map_or_else(
                || text.to_owned(),
                |reason| format!("inputs/{reason}: {text}"),
            )
        })
        .unwrap_or_else(|| panic!("{id}: {row:#}"))
}

/// R23: a capitalised name where the name is also a token reads as a variable, which every end
/// matches, so `<out> Other </out>` would be met by the end `<out> Lbla </out>`. Such a pattern
/// refuses the case (`inputs`/`expectation-value`), naming the variable, its place, its token
/// and its cast, at a cell of sort `Name` and at one of sort `K` (whose terms include every
/// token) alike. Written as the token, the expectation is unmet (and met by the end's own
/// token); written as a variable with its sort cast, or as `_`, it is admitted and met.
#[test]
fn a_variable_spelled_as_a_token_where_it_stands_refuses_the_case() {
    let say = |expect: &str| case("say Lbla", &format!("ends = [{expect}]"));
    let dir = tokens_flow(
        "tokens",
        &[
            ("name-bare.toml", &say(r#""<out> Other </out>""#)),
            (
                "name-token.toml",
                &say(r#""<out> #token(\"Other\", \"Name\") </out>""#),
            ),
            (
                "name-own-token.toml",
                &say(r#""<out> #token(\"Lbla\", \"Name\") </out>""#),
            ),
            ("name-cast.toml", &say(r#""<out> Other:Name </out>""#)),
            ("k-bare.toml", &say(r#""<log> Other </log>""#)),
            (
                "k-token.toml",
                &say(r#""<log> #token(\"Other\", \"Name\") </log>""#),
            ),
            ("k-cast.toml", &say(r#""<log> Other:K </log>""#)),
            ("k-anonymous.toml", &say(r#""<log> _ </log>""#)),
        ],
    );
    let (document, status) = coverage(&dir);
    let (checked, _) = check(&dir);
    for document in [&document, &checked] {
        for (id, place) in [("cases/name-bare.toml", "Name"), ("cases/k-bare.toml", "K")] {
            assert_eq!(
                refusal(document, id),
                format!(
                    "inputs/expectation-value: expect.ends[0]: the pattern does not lower: the \
                     pattern writes a variable spelled as a token: `Other` stands at `{place}`, \
                     and `Other` is also a token of `Name`: K reads it as a variable, which \
                     matches every `{place}`. Write `#token(\"Other\", \"Name\")` for the \
                     token, or `Other:{place}` for a variable"
                ),
                "{id}: {document:#}"
            );
            assert_eq!(verdict(document, id), "inconclusive", "{id}");
        }
    }
    for (id, expected) in [
        ("cases/name-token.toml", "does-not-hold"),
        ("cases/name-own-token.toml", "holds"),
        ("cases/name-cast.toml", "holds"),
        ("cases/k-token.toml", "does-not-hold"),
        ("cases/k-cast.toml", "holds"),
        ("cases/k-anonymous.toml", "holds"),
    ] {
        assert_eq!(verdict(&document, id), expected, "{id}: {document:#}");
        assert_eq!(row(&document, id)["class"], "comparable", "{id}");
    }
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
}

/// A definition shaped as KRS's native kore.k is: an `<answer>` cell whose content is an
/// application with token arguments (`done(N, I)`, `N` of the token sort `Name`), beside `<k>`
/// and `<steps>`. `say N` ends with `done(N, 1)` after one step; `choose N` ends with `done(N, 1)`
/// or `done(N, 2)`.
const CELLS_K: &str = r#"
module CELLS-SYNTAX
  imports INT-SYNTAX
  syntax Name ::= r"[A-Z][a-zA-Z]*" [token]
  syntax Pgm ::= "say" Name | "choose" Name
endmodule

module CELLS
  imports CELLS-SYNTAX
  imports INT
  syntax Answer ::= done(Name, Int) | "none"
  configuration <k> $PGM:Pgm </k> <answer> none </answer> <steps> 0 </steps>
  rule <k> say N:Name => .K </k> <answer> _ => done(N, 1) </answer> <steps> S => S +Int 1 </steps>
  rule <k> choose N:Name => .K </k> <answer> _ => done(N, 1) </answer>
  rule <k> choose N:Name => .K </k> <answer> _ => done(N, 2) </answer>
endmodule
"#;

/// A K flow in a scratch directory `name` over [`CELLS_K`], each case `(file, text)` under
/// `cases/`.
fn cells_flow(name: &str, cases: &[(&str, &str)]) -> PathBuf {
    let dir = scratch(name);
    write(&dir.join("cells.k"), CELLS_K);
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"cells.k\"\nmain_module = \"CELLS\"\nsyntax_module = \
         \"CELLS-SYNTAX\"\n\n[[program]]\ncases = \"cases/*.toml\"\n",
    );
    for (file, text) in cases {
        write(&dir.join("cases").join(file), text);
    }
    dir
}

/// KN-1: an element of `ends` may state cells by name and content, `{ cells = { answer = ".." } }`,
/// the pattern of those cells, every other cell left out. Met: one cell, written with `#token`
/// as a printer of terms writes a token; two cells in one table, one end matching both; a content
/// with a variable, met by both ends of a run with two; strings and tables in one list. Unmet: a
/// content no end has, whose difference prints the table as written. Refused at admission
/// (`inputs`/`expectation-value`): a cell the configuration does not declare, naming its cells;
/// an empty `cells`; a key beside `cells` other than `requires`; and a capitalised name in a content where the name is
/// also a token (R23), since a content is lowered as every pattern is. `check` reads the same
/// verdicts from the records.
#[test]
fn an_expectation_may_state_cells_by_name_and_content() {
    let ann = r#"done(#token(\"Ann\", \"Name\"), 1)"#;
    let bob = r#"done(#token(\"Bob\", \"Name\"), 1)"#;
    let cases = [
        (
            "met.toml",
            case(
                "say Ann",
                &format!("ends = [{{ cells = {{ answer = \"{ann}\" }} }}]"),
            ),
        ),
        (
            "two-cells.toml",
            case(
                "say Ann",
                &format!("ends = [{{ cells = {{ answer = \"{ann}\", steps = \"1\" }} }}]"),
            ),
        ),
        (
            "variable.toml",
            case(
                "choose Ann",
                r#"ends = [{ cells = { answer = "done(#token(\"Ann\", \"Name\"), I:Int)" } }]"#,
            ),
        ),
        (
            "mixed.toml",
            case(
                "choose Ann",
                &format!(
                    "ends = [\"<answer> done(#token(\\\"Ann\\\", \\\"Name\\\"), 2) </answer>\", \
                     {{ cells = {{ answer = \"{ann}\" }} }}]"
                ),
            ),
        ),
        (
            "unmet.toml",
            case(
                "say Ann",
                &format!("ends = [{{ cells = {{ answer = \"{bob}\" }} }}]"),
            ),
        ),
        (
            "unknown.toml",
            case("say Ann", "ends = [{ cells = { result = \"1\" } }]"),
        ),
        ("empty.toml", case("say Ann", "ends = [{ cells = {} }]")),
        (
            "other-key.toml",
            case(
                "say Ann",
                &format!("ends = [{{ cells = {{ answer = \"{ann}\" }}, ensures = \"true\" }}]"),
            ),
        ),
        (
            "token-bare.toml",
            case(
                "say Ann",
                "ends = [{ cells = { answer = \"done(Other, 1)\" } }]",
            ),
        ),
    ];
    let cases: Vec<(&str, &str)> = cases
        .iter()
        .map(|(file, text)| (*file, text.as_str()))
        .collect();
    let dir = cells_flow("cells", &cases);
    let (document, status) = coverage(&dir);
    let (checked, _) = check(&dir);
    for id in [
        "cases/met.toml",
        "cases/two-cells.toml",
        "cases/variable.toml",
        "cases/mixed.toml",
    ] {
        assert_eq!(verdict(&document, id), "holds", "{id}: {document:#}");
        assert_eq!(verdict(&checked, id), "holds", "{id}: {checked:#}");
    }
    assert_eq!(
        row(&document, "cases/variable.toml")["ends"]
            .as_array()
            .map(Vec::len),
        Some(2),
        "{document:#}"
    );
    let unmet = &row(&document, "cases/unmet.toml")["expectation"];
    assert_eq!(unmet["verdict"], "does-not-hold", "{document:#}");
    assert_eq!(unmet["difference"]["format"], "kink-k-ends/1", "{unmet:#}");
    // The difference prints the element as written: a table, not the composed text.
    assert_eq!(
        unmet["difference"]["ends"],
        serde_json::json!([{"cells": {"answer": "done(#token(\"Bob\", \"Name\"), 1)"}}]),
        "{unmet:#}"
    );
    assert_eq!(
        row(&checked, "cases/unmet.toml")["expectation"]["difference"],
        unmet["difference"],
        "{checked:#}"
    );
    // The text rendering reads a document whose difference holds a table element.
    let text = kink_flow::coverage::text(&document).unwrap();
    assert!(
        text.contains(
            "\nexpectations: 4 holds, 1 does-not-hold, 4 inconclusive; 0 programs state none\n"
        ),
        "{text}"
    );
    for document in [&document, &checked] {
        let unknown = refusal(document, "cases/unknown.toml");
        assert_eq!(
            unknown,
            "inputs/expectation-value: expect.ends[0].cells: `result` is no cell of the \
             configuration, whose cells are `k`, `answer`, `steps`",
            "{document:#}"
        );
        let empty = refusal(document, "cases/empty.toml");
        assert!(
            empty.starts_with("inputs/expectation-value: expect.ends[0].cells: an empty table"),
            "{empty}"
        );
        let other = refusal(document, "cases/other-key.toml");
        assert!(
            other.starts_with("inputs/expectation-value: expect.ends[0].ensures:")
                && other.contains("string form"),
            "{other}"
        );
        let bare = refusal(document, "cases/token-bare.toml");
        assert!(
            bare.starts_with(
                "inputs/expectation-value: expect.ends[0]: the pattern does not lower: the \
                 pattern writes a variable spelled as a token: `Other` stands at `Name`"
            ),
            "{bare}"
        );
        for id in [
            "cases/unknown.toml",
            "cases/empty.toml",
            "cases/other-key.toml",
            "cases/token-bare.toml",
        ] {
            assert_eq!(verdict(document, id), "inconclusive", "{id}");
        }
    }
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
}

/// A specification whose answers carry a set and a string, as an answer cell of a definition that
/// names catalogue ids and tickets does ([`a_cells_table_may_state_a_requires`]).
const GUARDED_K: &str = r#"
module GUARDED-SYNTAX
  syntax Pgm ::= "good" | "bad" | "empty" | "tick" | "tock"
endmodule

module GUARDED
  imports GUARDED-SYNTAX
  imports STRING
  imports SET
  imports BOOL
  imports K-EQUAL
  syntax Answer ::= open(Set) | unsupported(String) | "none"
  configuration <k> $PGM:Pgm </k> <answer> none </answer>
  rule <k> good => .K </k> <answer> _ => open(SetItem("a") SetItem("b")) </answer>
  rule <k> bad => .K </k> <answer> _ => open(SetItem("a") SetItem("z")) </answer>
  rule <k> empty => .K </k> <answer> _ => open(.Set) </answer>
  rule <k> tick => .K </k> <answer> _ => unsupported("T1") </answer>
  rule <k> tock => .K </k> <answer> _ => unsupported("T9") </answer>
endmodule
"#;

/// RULEDFIX: a table element of `ends` may state `requires`, a condition on its contents'
/// variables, written as a printer of terms writes it (labels in backquotes, tokens as
/// `#token`). Met where the end's cells match and the condition holds: an open set whose ids are
/// all among those allowed, and a ticket among those named. Unmet, a decided `no` and never
/// inconclusive, where the cells match but the condition is refuted: an id outside the allowed
/// set, the empty set, and a ticket not named. A document prints the element as written, with its
/// `requires`. `check` reads the same verdicts from the records. A `requires` that is no nonempty
/// string is refused at admission.
#[test]
fn a_cells_table_may_state_a_requires() {
    let string = |s: &str| format!(r#"#token(\"\\\"{s}\\\"\", \"String\")"#);
    let set = |ids: &[&str]| {
        ids.iter().rev().fold(String::new(), |rest, id| {
            let item = format!("`SetItem`({})", string(id));
            if rest.is_empty() { item } else { format!("`_Set_`({item}, {rest})") }
        })
    };
    let allowed = set(&["a", "b", "c"]);
    let open = format!(
        "{{ cells = {{ answer = \"open(S)\" }}, requires = \"`_andBool_`(`_==K_`(`Set:difference`(S, {allowed}), `.Set`(.KList)), `_=/=K_`(S, `.Set`(.KList)))\" }}"
    );
    let tickets = set(&["T1", "T2"]);
    let ticket = format!(
        "{{ cells = {{ answer = \"unsupported(T)\" }}, requires = \"`Set:in`(T, {tickets})\" }}"
    );
    let ends = format!("ends = [{open}, {ticket}]");
    let cases = [
        ("good.toml", case("good", &ends)),
        ("bad.toml", case("bad", &ends)),
        ("empty.toml", case("empty", &ends)),
        ("tick.toml", case("tick", &ends)),
        ("tock.toml", case("tock", &ends)),
        (
            "blank.toml",
            case("tick", "ends = [{ cells = { answer = \"unsupported(T)\" }, requires = \" \" }]"),
        ),
    ];
    let cases: Vec<(&str, &str)> = cases
        .iter()
        .map(|(file, text)| (*file, text.as_str()))
        .collect();
    let dir = scratch("guarded");
    write(&dir.join("guarded.k"), GUARDED_K);
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"guarded.k\"\nmain_module = \"GUARDED\"\nsyntax_module = \
         \"GUARDED-SYNTAX\"\n\n[[program]]\ncases = \"cases/*.toml\"\n",
    );
    for (file, text) in &cases {
        write(&dir.join("cases").join(file), text);
    }
    let (document, _) = coverage(&dir);
    let (checked, _) = check(&dir);
    for document in [&document, &checked] {
        for id in ["cases/good.toml", "cases/tick.toml"] {
            assert_eq!(verdict(document, id), "holds", "{id}: {document:#}");
        }
        for id in ["cases/bad.toml", "cases/empty.toml", "cases/tock.toml"] {
            assert_eq!(verdict(document, id), "does-not-hold", "{id}: {document:#}");
        }
        let blank = refusal(document, "cases/blank.toml");
        assert!(
            blank.starts_with("inputs/expectation-value: expect.ends[0].requires: an empty text"),
            "{blank}"
        );
    }
    let bad = &row(&document, "cases/bad.toml")["expectation"]["difference"]["ends"][0];
    assert_eq!(bad["cells"]["answer"], "open(S)", "{bad:#}");
    assert!(
        bad["requires"].as_str().is_some_and(|r| r.contains("Set:difference")),
        "{bad:#}"
    );
}

/// The flow's expectation waiver of `program`: the specification reaches `ends` today.
fn gap(program: &str, ends: &str) -> String {
    format!(
        "\n[[waiver]]\ncheck = \"expectation\"\nprogram = \"cases/{program}\"\n\
         cites = \"kk:t1-the-text\"\nreason = \"the text rules otherwise; the specification is \
         behind\"\nreaches = {{ ends = [\"{ends}\"] }}\n"
    )
}

/// `[[waiver]] check = "expectation"` (`kink_flow::manifest::SpecGap`): an expectation that does
/// not hold and whose `reaches` the baseline reaches is `waived` (outcome `waived`), status 0,
/// counted on its own; one whose `reaches` it does not reach stays `does-not-hold` (status 1,
/// outcome `not-waived`), the waiver's own verdict beside it; an expectation that holds under a
/// waiver holds, and the waiver has lapsed (outcome `lapsed`, status 1). `check` reads the same
/// from the records.
#[test]
fn an_expectation_waiver_waives_what_the_specification_reaches() {
    let waived = flow(
        "gap-waived",
        "",
        &gap("wrong.toml", "<k> 3 </k>"),
        &[
            ("wrong.toml", &case("1 + 2", "ends = [\"<k> 4 </k>\"]")),
            ("met.toml", &case("1 + 2", "ends = [\"<k> 3 </k>\"]")),
        ],
    );
    let (document, status) = coverage(&waived);
    let wrong = &row(&document, "cases/wrong.toml")["expectation"];
    assert_eq!(wrong["verdict"], "waived", "{document:#}");
    // The ruling's difference is kept: the waiver explains it, it does not erase it.
    assert_eq!(
        wrong["difference"]["ends"],
        serde_json::json!(["<k> 4 </k>"]),
        "{wrong:#}"
    );
    assert_eq!(
        (
            &wrong["waiver"]["reaches"],
            &wrong["waiver"]["outcome"],
            &wrong["waiver"]["cites"]
        ),
        (
            &serde_json::json!("holds"),
            &serde_json::json!("waived"),
            &serde_json::json!("kk:t1-the-text")
        ),
        "{wrong:#}"
    );
    assert!(
        wrong["waiver"]["reason"]
            .as_str()
            .unwrap()
            .contains("behind"),
        "{wrong:#}"
    );
    assert_eq!(status, EXIT_YES, "{document:#}");
    let text = kink_flow::coverage::text(&document).unwrap();
    assert!(
        text.contains(
            "\nexpectations: 1 holds, 0 does-not-hold, 1 waived, 0 inconclusive; 0 programs state none\n"
        ),
        "{text}"
    );
    let (checked, _) = check(&waived);
    assert_eq!(
        verdict(&checked, "cases/wrong.toml"),
        "waived",
        "{checked:#}"
    );

    let missed = flow(
        "gap-missed",
        "",
        &gap("wrong.toml", "<k> 5 </k>"),
        &[("wrong.toml", &case("1 + 2", "ends = [\"<k> 4 </k>\"]"))],
    );
    let (document, status) = coverage(&missed);
    let wrong = &row(&document, "cases/wrong.toml")["expectation"];
    assert_eq!(wrong["verdict"], "does-not-hold", "{document:#}");
    assert_eq!(
        (&wrong["waiver"]["reaches"], &wrong["waiver"]["outcome"]),
        (
            &serde_json::json!("does-not-hold"),
            &serde_json::json!("not-waived")
        ),
        "{wrong:#}"
    );
    assert_eq!(status, EXIT_NO, "{document:#}");

    let closed = flow(
        "gap-lapsed",
        "",
        &gap("met.toml", "<k> 5 </k>"),
        &[("met.toml", &case("1 + 2", "ends = [\"<k> 3 </k>\"]"))],
    );
    let (document, status) = coverage(&closed);
    let met = &row(&document, "cases/met.toml")["expectation"];
    assert_eq!(met["verdict"], "holds", "{document:#}");
    assert_eq!(met["waiver"]["outcome"], "lapsed", "{met:#}");
    assert!(met["waiver"]["reaches"].is_null(), "{met:#}");
    assert_eq!(status, EXIT_NO, "{document:#}");
}

/// What an expectation waiver's `reaches` states is read as an expectation is: a pattern that
/// does not parse refuses the case, naming `waiver.reaches`.
#[test]
fn an_expectation_waiver_that_does_not_read_refuses_the_case() {
    let dir = flow(
        "gap-unread",
        "",
        &gap("wrong.toml", "<k> ( </k>"),
        &[("wrong.toml", &case("1 + 2", "ends = [\"<k> 4 </k>\"]"))],
    );
    let (document, _) = coverage(&dir);
    let wrong = row(&document, "cases/wrong.toml");
    assert_eq!(wrong["class"], "refused", "{wrong:#}");
    assert!(
        wrong["cause"]
            .as_str()
            .unwrap()
            .contains("expectation-value: waiver.reaches"),
        "{wrong:#}"
    );
}

/// An expectation waiver names one program of the flow, once, which states an expectation the
/// flow checks, with a reason and something the specification reaches; anything else refuses the
/// manifest.
#[test]
fn an_expectation_waiver_names_a_program_with_an_expectation() {
    let refusal = |name: &str, extra: &str| {
        let dir = flow(
            name,
            "",
            extra,
            &[
                ("wrong.toml", &case("1 + 2", "ends = [\"<k> 4 </k>\"]")),
                ("bare.toml", "[inputs]\nPGM = \"1 + 2\"\n"),
            ],
        );
        FlowManifest::read(&dir.join("FLOW.toml"))
            .err()
            .unwrap_or_else(|| panic!("{name}: the manifest reads"))
            .to_string()
    };
    let unknown = refusal("gap-unknown", &gap("nothing.toml", "<k> 3 </k>"));
    assert!(unknown.contains("is no program of the flow"), "{unknown}");
    let twice = refusal(
        "gap-twice",
        &format!(
            "{}{}",
            gap("wrong.toml", "<k> 3 </k>"),
            gap("wrong.toml", "<k> 3 </k>")
        ),
    );
    assert!(twice.contains("is waived twice"), "{twice}");
    let nothing = refusal("gap-nothing", &gap("bare.toml", "<k> 3 </k>"));
    assert!(nothing.contains("the waiver accepts nothing"), "{nothing}");
    let blank = refusal(
        "gap-blank",
        "\n[[waiver]]\ncheck = \"expectation\"\nprogram = \"cases/wrong.toml\"\ncites = \"c\"\n\
         reason = \" \"\nreaches = { ends = [\"<k> 3 </k>\"] }\n",
    );
    assert!(blank.contains("waiver[0].reason"), "{blank}");
    let empty = refusal(
        "gap-empty",
        "\n[[waiver]]\ncheck = \"expectation\"\nprogram = \"cases/wrong.toml\"\ncites = \"c\"\n\
         reason = \"r\"\nreaches = {}\n",
    );
    assert!(
        empty.contains("states nothing the specification reaches"),
        "{empty}"
    );
}

/// The rule `add` doubles instead of adding: `1 + 2` ends in 2, not 3.
const MULTIPLIED: &str = "[[mutation]]\nid = \"multiplied\"\nnote = \"add multiplies\"\n\n  \
     [[mutation.edit]]\n  rule = \"add\"\n  find = \"I1 +Int I2\"\n  replace = \"I1 *Int I2\"\n";

mod kink_tier {
    use super::*;

    /// The uniform rule at the sites `a_run_its_own_expectation_refutes_counts_for_nothing` does not
    /// reach: `check --mutations` reads no witness from a refuted run's record (`add`'s mutation is
    /// `unmatched-rule` with only that run matching it), `query` asks it no pattern (an obligation
    /// only it would hit is `open`), `run --full`'s kill matrix has no entry for it (but for a
    /// waived run at its waiver's `reaches`, which kills, and has its entry marked `waived`), and
    /// `prune` keeps its case. With the expectation met, each counts the run.
    #[test]
    #[ignore = "kink"]
    fn every_site_of_the_uniform_rule_leaves_a_refuted_run_out() {
        let sum = "cases/sum.toml";
        for (name, expect, extra, refuted) in [
            ("sites-met", "ends = [\"<k> 3 </k>\"]", String::new(), false),
            (
                "sites-unmet",
                "ends = [\"<k> 4 </k>\"]",
                String::new(),
                true,
            ),
            (
                "sites-waived",
                "ends = [\"<k> 4 </k>\"]",
                gap("sum.toml", "<k> 3 </k>"),
                true,
            ),
        ] {
            let dir = flow(
                name,
                "",
                &extra,
                &[
                    ("sum.toml", &case("1 + 2", expect)),
                    (
                        "choice.toml",
                        &case("choose", "ends = [\"<k> 1 </k>\", \"<k> 2 </k>\"]"),
                    ),
                ],
            );
            write(&dir.join("MUTATIONS.toml"), MULTIPLIED);
            write(
                &dir.join("PATTERNS.toml"),
                "[[pattern]]\nid = \"three\"\npattern = \"<k> 3 </k>\"\n",
            );
            // `check` reads the records `coverage` wrote.
            let _ = coverage(&dir);
            let command = |command: FlowCommand| {
                let manifest = manifest(&dir);
                on_stack(move || run_command(&manifest, &command, &FrontEnd::default())).0
            };
            let checked = command(FlowCommand::Check(CheckOptions {
                mutations: Some(dir.join("MUTATIONS.toml")),
                ..CheckOptions::default()
            }));
            assert_eq!(
                checked.to_string().contains("\"unmatched-rule\""),
                refuted,
                "{name}: {checked:#}"
            );
            let queried = command(FlowCommand::Query {
                patterns: Some(dir.join("PATTERNS.toml")),
                options: kink_flow::query::QueryOptions::default(),
                progress: false,
            });
            let obligation = &queried["obligations"][0];
            if refuted {
                assert_eq!(obligation["status"], "open", "{name}: {obligation:#}");
            } else {
                assert_eq!(
                    (&obligation["status"], &obligation["witness"]),
                    (&serde_json::json!("hit"), &serde_json::json!(sum)),
                    "{name}: {obligation:#}"
                );
            }
            let full = command(FlowCommand::Run {
                mutations: dir.join("MUTATIONS.toml"),
                options: kink_flow::search::RunOptions {
                    schedule: kink_campaign::ScheduleMode::Full,
                    ..kink_flow::search::RunOptions::default()
                },
                mode: kink_flow::search::RunMode::Search,
                output: OutputFormat::Json,
                progress: false,
            });
            let in_matrix = full["matrix"]["programs"]
                .as_array()
                .unwrap_or_else(|| panic!("{name}: {full:#}"))
                .iter()
                .any(|entry| entry["id"] == sum);
            // A waived program at its waiver's `reaches` kills outside O (`search::waived`), so
            // its entry is there, marked `waived`, as `killed_by` names it.
            let waived = !extra.is_empty();
            assert_eq!(
                in_matrix,
                !refuted || waived,
                "{name}: {:#}",
                full["matrix"]
            );
            let pruned = command(FlowCommand::Prune {
                mutations: Some(dir.join("MUTATIONS.toml")),
                patterns: Some(dir.join("PATTERNS.toml")),
                options: kink_flow::prune::PruneOptions::default(),
                output: OutputFormat::Json,
                progress: false,
            });
            if refuted {
                assert!(
                    pruned["redundant"]
                        .as_array()
                        .is_none_or(|ids| ids.iter().all(|entry| !entry.to_string().contains(sum))),
                    "{name}: {pruned:#}"
                );
            }
        }
    }

    /// A program whose run refutes its own expectation, unmet or waived, counts towards no
    /// obligation (`kink_flow::results::counts`): `add` is fired by it, and the program is listed
    /// as uncounted. An unmet one counts towards no kill either: `add`'s mutant differs from the
    /// baseline on it, and is not killed by it. A waived one whose baseline reaches what the
    /// waiver states kills the mutant (`kink_flow::expect::waived_at_reaches`): the waiver says
    /// what the baseline is, and the mutant's `<k> 2 </k>` misses the ruling's `<k> 4 </k>` too,
    /// so the corpus tells it from the specification. With the expectation met, the same program
    /// kills the mutant and covers `add`.
    #[test]
    #[ignore = "kink"]
    fn a_run_its_own_expectation_refutes_counts_for_nothing() {
        let run = |name: &str, expect: &str, extra: &str| {
            let dir = flow(
                name,
                "",
                extra,
                &[
                    ("sum.toml", &case("1 + 2", expect)),
                    (
                        "choice.toml",
                        &case("choose", "ends = [\"<k> 1 </k>\", \"<k> 2 </k>\"]"),
                    ),
                ],
            );
            write(&dir.join("MUTATIONS.toml"), MULTIPLIED);
            let (coverage, _) = coverage(&dir);
            let manifest = manifest(&dir);
            let mutations = dir.join("MUTATIONS.toml");
            let (run, _) = on_stack(move || {
                run_command(
                    &manifest,
                    &FlowCommand::Run {
                        mutations,
                        options: kink_flow::search::RunOptions::default(),
                        mode: kink_flow::search::RunMode::Search,
                        output: OutputFormat::Json,
                        progress: false,
                    },
                    &FrontEnd::default(),
                )
            });
            let add = coverage["families"]["rules"]["items"]
                .as_array()
                .unwrap()
                .iter()
                .find(|item| item["id"] == "rule:ENDS.add")
                .cloned()
                .unwrap_or_else(|| panic!("no item of `add`: {coverage:#}"));
            let mutation = run["mutations"][0].clone();
            (add, mutation, run)
        };
        let sum = serde_json::json!("cases/sum.toml");
        let (add, mutation, document) = run("counts-met", "ends = [\"<k> 3 </k>\"]", "");
        assert!(
            add["fired_by"].as_array().unwrap().contains(&sum),
            "{add:#}"
        );
        assert_eq!(mutation["killer"], sum, "{document:#}");
        for (name, expect, extra, kills) in [
            (
                "counts-unmet",
                "ends = [\"<k> 4 </k>\"]",
                String::new(),
                false,
            ),
            (
                "counts-waived",
                "ends = [\"<k> 4 </k>\"]",
                gap("sum.toml", "<k> 3 </k>"),
                true,
            ),
        ] {
            let (add, mutation, document) = run(name, expect, &extra);
            assert!(
                !add["fired_by"].as_array().unwrap().contains(&sum),
                "{name}: {add:#}"
            );
            assert!(
                add["uncounted"]["fired_by"]
                    .as_array()
                    .unwrap()
                    .contains(&sum),
                "{name}: {add:#}"
            );
            if kills {
                assert_eq!(
                    (&mutation["status"], &mutation["killer"]),
                    (&serde_json::json!("killed"), &sum),
                    "{name}: {document:#}"
                );
                assert!(
                    mutation.get("waiver_fixes").is_none(),
                    "{name}: {mutation:#}"
                );
            } else {
                assert_ne!(mutation["killer"], sum, "{name}: {document:#}");
                assert_ne!(mutation["status"], "killed", "{name}: {document:#}");
            }
        }
    }

    /// `[ruled]` (`kink_flow::manifest::RuledSection`): `sum` (`1 + 2`) states two acceptable
    /// ends, `<k> 3 </k>` and `<k> 4 </k>`, and its baseline ends at 3. Unlisted, it kills by a
    /// difference from its baseline: `one-more`'s 4 is killed. Listed, it is judged by its
    /// ruling: `one-more`'s 4 meets the ruling, so the difference kills nothing and is reported
    /// (`ruled_beside`, the document's `ruled.beside`), on a warm run as on a cold one, and the
    /// row survives; `multiplied`'s 2 is refuted by the ruling and is killed by `sum`, first-kill
    /// and `--full` alike (`killed_by`). Listed, it still counts: `coverage` has it fire `add`.
    #[test]
    #[ignore = "kink"]
    fn a_ruled_program_kills_only_where_its_ruling_refutes_the_mutant() {
        let sum = serde_json::json!("cases/sum.toml");
        let ruled_flow = |name: &str, listed: bool| {
            let extra = if listed {
                "\n[ruled]\nprograms = \"RULED.toml\"\n"
            } else {
                ""
            };
            let dir = flow(
                name,
                "",
                extra,
                &[
                    (
                        "sum.toml",
                        &case("1 + 2", "ends = [\"<k> 3 </k>\", \"<k> 4 </k>\"]"),
                    ),
                    (
                        "choice.toml",
                        &case("choose", "ends = [\"<k> 1 </k>\", \"<k> 2 </k>\"]"),
                    ),
                ],
            );
            write(
                &dir.join("RULED.toml"),
                "source = \"a unit test's ruling\"\nprograms = [\"cases/sum.toml\"]\n",
            );
            dir
        };
        let (document, _) = run_list(&ruled_flow("ruled-unlisted", false), ONE_MORE);
        let row = &document["mutations"][0];
        assert_eq!(
            (&row["status"], &row["killer"]),
            (&serde_json::json!("killed"), &sum),
            "{document:#}"
        );
        assert!(document.get("ruled").is_none(), "{document:#}");
        let dir = ruled_flow("ruled-listed", true);
        let (cold, _) = run_list(&dir, ONE_MORE);
        let (warm, _) = run_list(&dir, ONE_MORE);
        for document in [&cold, &warm] {
            let row = &document["mutations"][0];
            assert_eq!(row["status"], "survived", "{document:#}");
            assert_eq!(row["ruled_beside"], serde_json::json!([sum]), "{row:#}");
            assert!(row.get("waiver_fixes").is_none(), "{row:#}");
            assert!(row.get("ruled_undecided").is_none(), "{row:#}");
            let ruled = &document["ruled"];
            assert_eq!(
                (
                    &ruled["programs"],
                    &ruled["listed"],
                    &ruled["ruled"],
                    &ruled["not_ruled"],
                    &ruled["beside"]
                ),
                (
                    &serde_json::json!("RULED.toml"),
                    &serde_json::json!(1),
                    &serde_json::json!(1),
                    &serde_json::json!([]),
                    &serde_json::json!([{"mutation": "one-more", "program": sum}])
                ),
                "{document:#}"
            );
        }
        let (document, _) = run_list(&dir, MULTIPLIED);
        let row = &document["mutations"][0];
        assert_eq!(
            (&row["status"], &row["killer"]),
            (&serde_json::json!("killed"), &sum),
            "{document:#}"
        );
        let manifest = manifest(&dir);
        let mutations = dir.join("MUTATIONS.toml");
        let (full, _) = on_stack(move || {
            run_command(
                &manifest,
                &FlowCommand::Run {
                    mutations,
                    options: kink_flow::search::RunOptions {
                        schedule: kink_campaign::ScheduleMode::Full,
                        ..kink_flow::search::RunOptions::default()
                    },
                    mode: kink_flow::search::RunMode::Search,
                    output: OutputFormat::Json,
                    progress: false,
                },
                &FrontEnd::default(),
            )
        });
        assert_eq!(
            full["mutations"][0]["killed_by"],
            serde_json::json!([sum]),
            "{full:#}"
        );
        let (coverage, _) = coverage(&dir);
        let add = coverage["families"]["rules"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["id"] == "rule:ENDS.add")
            .cloned()
            .unwrap_or_else(|| panic!("no item of `add`: {coverage:#}"));
        assert!(
            add["fired_by"].as_array().unwrap().contains(&sum),
            "{add:#}"
        );
    }

    /// `[ruled]`'s list is decoded as `[owed]`'s, naming `ruled.programs`, and a program may not
    /// be on both lists.
    #[test]
    #[ignore = "kink"]
    fn a_ruled_list_is_refused_where_it_is_stale_or_owed() {
        let listed = |name: &str, extra: &str, ruled: &str| {
            let dir = flow(
                name,
                "",
                &format!("\n[ruled]\nprograms = \"RULED.toml\"\n{extra}"),
                &[("sum.toml", &case("1 + 2", "ends = [\"<k> 3 </k>\"]"))],
            );
            write(&dir.join("RULED.toml"), ruled);
            write(
                &dir.join("OWED.toml"),
                "source = \"a unit test's boundary\"\nprograms = [\"cases/sum.toml\"]\n",
            );
            FlowManifest::read(&dir.join("FLOW.toml"))
        };
        let error = listed(
            "ruled-stale",
            "",
            "source = \"t\"\nprograms = [\"cases/gone.toml\"]\n",
        )
        .unwrap_err();
        assert_eq!(error.key, "ruled.programs", "{error:?}");
        let error = listed(
            "ruled-owed",
            "\n[owed]\nprograms = \"OWED.toml\"\n",
            "source = \"t\"\nprograms = [\"cases/sum.toml\"]\n",
        )
        .unwrap_err();
        assert_eq!(error.key, "ruled.programs", "{error:?}");
        assert!(error.message.contains("[owed]"), "{error:?}");
        let manifest = listed(
            "ruled-ok",
            "",
            "source = \"t\"\nprograms = [\"cases/sum.toml\"]\n",
        )
        .unwrap();
        assert_eq!(
            manifest
                .ruled
                .map(|ruled| ruled.programs.into_iter().collect::<Vec<_>>()),
            Some(vec!["cases/sum.toml".to_owned()])
        );
        // An entry may carry the producer's reason for listing it (`why`), which kink does not
        // read; it names a program as an id does, and states nothing else.
        let manifest = listed(
            "ruled-why",
            "",
            "source = \"t\"\nprograms = [{ program = \"cases/sum.toml\", why = \"p3\" }]\n",
        )
        .unwrap();
        assert_eq!(
            manifest
                .ruled
                .map(|ruled| ruled.programs.into_iter().collect::<Vec<_>>()),
            Some(vec!["cases/sum.toml".to_owned()])
        );
        for (name, ruled, says) in [
            (
                "ruled-why-key",
                "source = \"t\"\nprograms = [{ program = \"cases/sum.toml\", how = \"p3\" }]\n",
                "unknown key `how`",
            ),
            (
                "ruled-why-blank",
                "source = \"t\"\nprograms = [{ program = \"cases/sum.toml\", why = \" \" }]\n",
                "`programs[0].why` must be a nonblank string",
            ),
            (
                "ruled-why-no-program",
                "source = \"t\"\nprograms = [{ why = \"p3\" }]\n",
                "`programs[0].program` must be a program id",
            ),
            (
                "ruled-why-twice",
                "source = \"t\"\nprograms = [\"cases/sum.toml\", { program = \"cases/sum.toml\", why = \"p3\" }]\n",
                "twice",
            ),
        ] {
            let error = listed(name, "", ruled).unwrap_err();
            assert_eq!(error.key, "ruled.programs", "{name}: {error:?}");
            assert!(error.message.contains(says), "{name}: {error:?}");
        }
    }

    /// `run` over the flow in `dir` with the mutation list `mutations`: the document and status.
    fn run_list(dir: &Path, mutations: &str) -> (Value, u8) {
        write(&dir.join("MUTATIONS.toml"), mutations);
        let manifest = manifest(dir);
        let mutations = dir.join("MUTATIONS.toml");
        on_stack(move || {
            run_command(
                &manifest,
                &FlowCommand::Run {
                    mutations,
                    options: kink_flow::search::RunOptions::default(),
                    mode: kink_flow::search::RunMode::Search,
                    output: OutputFormat::Json,
                    progress: false,
                },
                &FrontEnd::default(),
            )
        })
    }

    /// `sum` (`1 + 2`, expected `<k> 4 </k>`) waived at `reaches`, beside `choice`, which `add`
    /// does not reach.
    fn waived_flow(name: &str, reaches: &str, extra: &str) -> PathBuf {
        flow(
            name,
            "",
            &format!("{}{extra}", gap("sum.toml", reaches)),
            &[
                ("sum.toml", &case("1 + 2", "ends = [\"<k> 4 </k>\"]")),
                (
                    "choice.toml",
                    &case("choose", "ends = [\"<k> 1 </k>\", \"<k> 2 </k>\"]"),
                ),
            ],
        )
    }

    /// A mutant of `add` that does not compile: `I3` is bound nowhere.
    const UNBOUND: &str = "[[mutation]]\nid = \"unbound\"\nnote = \"I3 is bound nowhere\"\n\n  \
         [[mutation.edit]]\n  rule = \"add\"\n  find = \"I1 +Int I2\"\n  replace = \"I1 +Int I3\"\n";

    /// A mutant of `add` that adds one more: `1 + 2` ends in `<k> 4 </k>`, the ruling's end.
    const ONE_MORE: &str = "[[mutation]]\nid = \"one-more\"\nnote = \"add adds one more\"\n\n  \
         [[mutation.edit]]\n  rule = \"add\"\n  find = \"I1 +Int I2\"\n  replace = \"I1 +Int I2 +Int 1\"\n";

    /// A waived program at its `reaches` whose mutant ends differ from the baseline's and meet the
    /// ruling is a candidate fix (`waiver_fixes`): never a kill, reported on the row, in the
    /// document and on stderr's line. A waived program whose baseline is off its `reaches` (the
    /// waiver is `not-waived`) kills nothing, whatever the mutant's ends.
    #[test]
    #[ignore = "kink"]
    fn a_waived_program_kills_only_off_the_ruling_and_at_its_reaches() {
        let sum = serde_json::json!("cases/sum.toml");
        // (b) the mutant meets the ruling: a candidate fix, the row survives, on a warm run as on
        // a cold one (the counting programs' records decide no kill; the waived one runs live).
        let dir = waived_flow("waived-fix", "<k> 3 </k>", "");
        let (cold, _) = run_list(&dir, ONE_MORE);
        let (document, _) = run_list(&dir, ONE_MORE);
        assert_eq!(
            (
                &cold["mutations"][0]["status"],
                &cold["mutations"][0]["waiver_fixes"]
            ),
            (
                &document["mutations"][0]["status"],
                &document["mutations"][0]["waiver_fixes"]
            ),
            "{cold:#}"
        );
        let row = &document["mutations"][0];
        assert_eq!(row["status"], "survived", "{document:#}");
        assert_eq!(row["waiver_fixes"], serde_json::json!([sum]), "{row:#}");
        assert_eq!(
            document["waiver_fixes"],
            serde_json::json!([{"mutation": "one-more", "program": sum}]),
            "{document:#}"
        );
        assert!(
            kink_flow::report::expectation_lines(&document).iter().any(
                |line| line.starts_with("mutation one-more: a candidate fix of cases/sum.toml")
            ),
            "{document:#}"
        );
        // (c) the baseline is off the waiver's `reaches`: no kill, no fix.
        for (mutations, id) in [(MULTIPLIED, "multiplied"), (ONE_MORE, "one-more")] {
            let dir = waived_flow(&format!("waived-off-{id}"), "<k> 5 </k>", "");
            let (document, _) = run_list(&dir, mutations);
            let row = &document["mutations"][0];
            assert_eq!(row["status"], "survived", "{id}: {document:#}");
            assert!(row.get("waiver_fixes").is_none(), "{id}: {row:#}");
            assert!(document.get("waiver_fixes").is_none(), "{id}: {document:#}");
        }
    }

    /// A mutation waiver whose `while_waived` names the waived program its survival rested on
    /// lapses once that program kills the mutant, as for any kill: the row is killed, and its
    /// waiver accepts nothing.
    #[test]
    #[ignore = "kink"]
    fn a_mutation_waiver_resting_on_a_waived_program_lapses_once_it_kills() {
        let dir = waived_flow(
            "waived-while",
            "<k> 3 </k>",
            "\n[[waiver]]\ncheck = \"mutation\"\nmutation = \"multiplied\"\n\
             cites = \"kk:t1-the-text\"\nreason = \"the case that kills it misses its own \
             expectation\"\nwhile_waived = [\"cases/sum.toml\"]\n",
        );
        // Cold, then warm: the counting program's agreement is a record, the waived kill is live.
        let (cold, _) = run_list(&dir, MULTIPLIED);
        let (document, status) = run_list(&dir, MULTIPLIED);
        assert_eq!(
            (
                &cold["mutations"][0]["status"],
                &cold["mutations"][0]["killer"]
            ),
            (
                &document["mutations"][0]["status"],
                &document["mutations"][0]["killer"]
            ),
            "{cold:#}"
        );
        let row = &document["mutations"][0];
        assert_eq!(
            (&row["status"], &row["killer"]),
            (
                &serde_json::json!("killed"),
                &serde_json::json!("cases/sum.toml")
            ),
            "{document:#}"
        );
        assert_eq!(row["expectation"]["waiver"]["outcome"], "lapsed", "{row:#}");
        assert_eq!(status, EXIT_NO, "{document:#}");
    }

    /// `run` over the flow in `dir` with the mutation list `mutations` and `options`.
    fn run_with(
        dir: &Path,
        mutations: &str,
        options: kink_flow::search::RunOptions,
    ) -> (Value, u8) {
        run_mode(dir, mutations, options, kink_flow::search::RunMode::Search)
    }

    /// [`run_with`] in `mode` (`run --verify`, say).
    fn run_mode(
        dir: &Path,
        mutations: &str,
        options: kink_flow::search::RunOptions,
        mode: kink_flow::search::RunMode,
    ) -> (Value, u8) {
        write(&dir.join("MUTATIONS.toml"), mutations);
        let manifest = manifest(dir);
        let mutations = dir.join("MUTATIONS.toml");
        on_stack(move || {
            run_command(
                &manifest,
                &FlowCommand::Run {
                    mutations,
                    options,
                    mode,
                    output: OutputFormat::Json,
                    progress: false,
                },
                &FrontEnd::default(),
            )
        })
    }

    /// The row's status, killer and candidate fixes, and whether it made a campaign call.
    fn verdict(document: &Value) -> (Value, Value, Value, bool) {
        let row = &document["mutations"][0];
        (
            row["status"].clone(),
            row["killer"].clone(),
            row.get("waiver_fixes").cloned().unwrap_or(Value::Null),
            row["calls"]
                .as_array()
                .is_some_and(|calls| !calls.is_empty()),
        )
    }

    /// A waived program's kill is the same under `run`, a warm `run`, `run --full` and `run
    /// --jobs`, and is cached: the waived program's outcome and mutant ends are records under
    /// their own keys, so a warm run makes no campaign call, and the expectation is judged on
    /// read: once it is edited so that the mutant's ends meet it, the warm row is a candidate
    /// fix with no call, and `--full` agrees.
    #[test]
    #[ignore = "kink"]
    fn a_waived_kill_is_cached_and_the_same_in_every_mode() {
        use kink_campaign::ScheduleMode;
        use kink_flow::search::RunOptions;
        let sum = serde_json::json!("cases/sum.toml");
        let killed = serde_json::json!("killed");
        let full = || RunOptions {
            schedule: ScheduleMode::Full,
            ..RunOptions::default()
        };
        let dir = waived_flow("waived-modes", "<k> 3 </k>", "");
        let (cold, _) = run_with(&dir, MULTIPLIED, RunOptions::default());
        assert_eq!(
            verdict(&cold),
            (killed.clone(), sum.clone(), Value::Null, true),
            "{cold:#}"
        );
        let (warm, _) = run_with(&dir, MULTIPLIED, RunOptions::default());
        assert_eq!(
            verdict(&warm),
            (killed.clone(), sum.clone(), Value::Null, false),
            "{warm:#}"
        );
        let (whole, _) = run_with(&dir, MULTIPLIED, full());
        let row = &whole["mutations"][0];
        assert_eq!(
            (&row["status"], &row["killer"], &row["killed_by"]),
            (&killed, &sum, &serde_json::json!([sum])),
            "{whole:#}"
        );
        // `--verify` and `--full --verify` agree with them: the waived program runs live, its
        // records (the outcome and the mutant's ends) are re-proved with no mismatch, and its kill
        // is folded as `run` folds it.
        let verify = kink_flow::search::RunMode::Verify;
        let (verified, _) = run_mode(&dir, MULTIPLIED, RunOptions::default(), verify);
        assert_eq!(
            verified["mismatches"],
            serde_json::json!([]),
            "{verified:#}"
        );
        assert_eq!(
            verdict(&verified),
            (killed.clone(), sum.clone(), Value::Null, true),
            "{verified:#}"
        );
        let (verified, _) = run_mode(&dir, MULTIPLIED, full(), verify);
        assert_eq!(
            verified["mismatches"],
            serde_json::json!([]),
            "{verified:#}"
        );
        let row = &verified["mutations"][0];
        assert_eq!(
            (&row["status"], &row["killer"], &row["killed_by"]),
            (&killed, &sum, &serde_json::json!([sum])),
            "{verified:#}"
        );
        // Cold under `--jobs`, in a cache of its own, with a second waived program so that the
        // waived phase's call is a pooled one; its killer is the first in `FLOW.toml`'s order.
        let jobs = waived_flow(
            "waived-modes-jobs",
            "<k> 3 </k>",
            &gap("twin.toml", "<k> 3 </k>"),
        );
        write(
            &jobs.join("cases").join("twin.toml"),
            &case("2 + 1", "ends = [\"<k> 4 </k>\"]"),
        );
        let (parallel, _) = run_with(
            &jobs,
            MULTIPLIED,
            RunOptions {
                jobs: std::num::NonZeroUsize::new(2),
                ..RunOptions::default()
            },
        );
        assert_eq!(
            verdict(&parallel),
            (killed.clone(), sum.clone(), Value::Null, true),
            "{parallel:#}"
        );
        // The ruling now says `<k> 2 </k>`, the mutant's end; the waiver still holds, since the
        // baseline reaches `<k> 3 </k>`. Judged on read: a candidate fix, with no call.
        write(
            &dir.join("cases").join("sum.toml"),
            &case("1 + 2", "ends = [\"<k> 2 </k>\"]"),
        );
        let (fixed, _) = run_with(&dir, MULTIPLIED, RunOptions::default());
        assert_eq!(
            verdict(&fixed),
            (
                serde_json::json!("survived"),
                Value::Null,
                serde_json::json!([sum]),
                false
            ),
            "{fixed:#}"
        );
        let (whole, _) = run_with(&dir, MULTIPLIED, full());
        let row = &whole["mutations"][0];
        assert_eq!(
            (&row["status"], &row["killed_by"], &row["waiver_fixes"]),
            (
                &serde_json::json!("survived"),
                &serde_json::json!([]),
                &serde_json::json!([sum])
            ),
            "{whole:#}"
        );
        // `--verify` judges the edited expectation as `run` does: a candidate fix, no kill.
        let (verified, _) = run_mode(&dir, MULTIPLIED, RunOptions::default(), verify);
        assert_eq!(
            verified["mismatches"],
            serde_json::json!([]),
            "{verified:#}"
        );
        assert_eq!(
            verdict(&verified),
            (
                serde_json::json!("survived"),
                Value::Null,
                serde_json::json!([sum]),
                true
            ),
            "{verified:#}"
        );
    }

    /// A selection that holds waived programs and no counting one (`run --full --program`, an
    /// empty O) runs the waived phase as an O that kills nothing does ("A waived program's
    /// kill"): selecting `sum` alone, the multiplying mutant is `killed` by it, cold (after a run
    /// selecting `choice` alone left the mutation's resolution memo, so the warm path must still
    /// run the waived program live) and warm (no call); the mutant that meets the ruling is a
    /// candidate fix, `not-killed-on-selection` with reason `no-selected-counting-program`; and
    /// a waived program off its `reaches`, which the phase does not judge, leaves the row
    /// `no-selected-comparable-program`, as before. Each listed projection follows the row's
    /// fold.
    #[test]
    #[ignore = "kink"]
    fn a_selection_of_waived_programs_alone_runs_the_waived_phase() {
        use kink_campaign::ScheduleMode;
        use kink_flow::search::{
            NO_SELECTED_COUNTING_PROGRAM, NO_SELECTED_PROGRAM, NOT_KILLED_ON_SELECTION, RunOptions,
        };
        let sum = serde_json::json!("cases/sum.toml");
        let select = |program: &str| RunOptions {
            schedule: ScheduleMode::Full,
            programs: vec![program.to_owned()],
            ..RunOptions::default()
        };
        let dir = waived_flow("waived-selected", "<k> 3 </k>", "");
        // `choice`, which `add` does not reach, alone: nothing kills, and the memo is written.
        let (document, _) = run_with(&dir, MULTIPLIED, select("cases/choice.toml"));
        let row = &document["mutations"][0];
        assert_eq!(row["status"], NOT_KILLED_ON_SELECTION, "{document:#}");
        assert!(row["reason"].is_null(), "{document:#}");
        for pass in ["cold", "warm"] {
            let (document, status) = run_with(&dir, MULTIPLIED, select("cases/sum.toml"));
            let row = &document["mutations"][0];
            assert_eq!(
                (&row["status"], &row["killer"], &row["killed_by"]),
                (
                    &serde_json::json!("killed"),
                    &sum,
                    &serde_json::json!([sum])
                ),
                "{pass}: {document:#}"
            );
            assert_eq!(row["witnesses"], serde_json::json!([]), "{pass}: {row:#}");
            assert!(row.get("waiver_fixes").is_none(), "{pass}: {row:#}");
            let executed = row["executed"]
                .as_array()
                .unwrap()
                .iter()
                .map(|entry| entry["program"].clone())
                .collect::<Vec<_>>();
            assert_eq!(executed, std::slice::from_ref(&sum), "{pass}: {row:#}");
            let called = row["calls"]
                .as_array()
                .is_some_and(|calls| !calls.is_empty());
            assert_eq!(called, pass == "cold", "{pass}: {row:#}");
            assert_eq!(status, EXIT_YES, "{pass}: {document:#}");
        }
        // The mutant meets the ruling: judged, a candidate fix, and no kill.
        let (document, status) = run_with(&dir, ONE_MORE, select("cases/sum.toml"));
        let row = &document["mutations"][0];
        assert_eq!(
            (&row["status"], &row["reason"], &row["waiver_fixes"]),
            (
                &serde_json::json!(NOT_KILLED_ON_SELECTION),
                &serde_json::json!(NO_SELECTED_COUNTING_PROGRAM),
                &serde_json::json!([sum])
            ),
            "{document:#}"
        );
        assert_eq!(status, EXIT_YES, "{document:#}");
        // A mutant that does not compile: the waived call is its only run, so its refusal is the
        // row's, never a judged no-kill.
        let (document, _) = run_with(&dir, UNBOUND, select("cases/sum.toml"));
        let row = &document["mutations"][0];
        assert_eq!(row["status"], "not-admitted", "{document:#}");
        assert_ne!(row["reason"], NO_SELECTED_COUNTING_PROGRAM, "{document:#}");
        // Off its `reaches`, `sum` is no waived program the phase judges: nothing can kill.
        let off = waived_flow("waived-selected-off", "<k> 5 </k>", "");
        let (document, _) = run_with(&off, MULTIPLIED, select("cases/sum.toml"));
        let row = &document["mutations"][0];
        assert_eq!(
            (&row["status"], &row["reason"]),
            (
                &serde_json::json!(NOT_KILLED_ON_SELECTION),
                &serde_json::json!(NO_SELECTED_PROGRAM)
            ),
            "{document:#}"
        );
        assert_eq!(row["executed"], serde_json::json!([]), "{row:#}");
        // Under the listed projections, each judged per program (its O part empty, then `sum`):
        // killed by `sum` wherever its view tells the mutant apart and the ruling misses it
        // there; `steps`, under which it agrees, is not killed (it keeps the empty O part's
        // `error`, README "A waived program's kill", open).
        let projected = flow(
            "waived-selected-projected",
            "",
            &format!("{PROJECTIONS}{}", gap("sum.toml", "<k> 3 </k>")),
            &[
                ("sum.toml", &case("1 + 2", "ends = [\"<k> 4 </k>\"]")),
                (
                    "choice.toml",
                    &case("choose", "ends = [\"<k> 1 </k>\", \"<k> 2 </k>\"]"),
                ),
            ],
        );
        let (document, status) = run_with(&projected, MULTIPLIED, select("cases/sum.toml"));
        assert_eq!(document["mutations"][0]["status"], "killed", "{document:#}");
        assert_eq!(status, EXIT_YES, "{document:#}");
        for (name, status, killer) in projection_statuses(&document) {
            if name == "steps" {
                assert_ne!(status, "killed", "{document:#}");
            } else {
                assert_eq!(
                    (status.as_str(), &killer),
                    ("killed", &sum),
                    "{name}: {document:#}"
                );
            }
        }
        // The candidate fix under the projections: nothing is killed, and the run asks nothing
        // of the corpus.
        let (document, status) = run_with(&projected, ONE_MORE, select("cases/sum.toml"));
        let row = &document["mutations"][0];
        assert_eq!(
            (&row["status"], &row["reason"]),
            (
                &serde_json::json!(NOT_KILLED_ON_SELECTION),
                &serde_json::json!(NO_SELECTED_COUNTING_PROGRAM)
            ),
            "{document:#}"
        );
        assert!(
            projection_statuses(&document)
                .iter()
                .all(|(_, status, _)| status != "killed"),
            "{document:#}"
        );
        assert_eq!(status, EXIT_YES, "{document:#}");
    }

    /// The listed projections of a flow that declares `[[projection]]`.
    const PROJECTIONS: &str = "\n[[projection]]\nname = \"default\"\n\n[[projection]]\n\
         name = \"k\"\ncompare = [\"k\"]\n\n[[projection]]\nname = \"steps\"\n\
         compare = [\"steps\"]\n\n[[projection]]\nname = \"sum\"\ndomain = [\"cases/sum.toml\"]\n";

    /// Each listed projection's status in `document`'s one row, `(name, status, killer)`.
    fn projection_statuses(document: &Value) -> Vec<(String, String, Value)> {
        document["mutations"][0]["projections"]
            .as_array()
            .unwrap_or_else(|| panic!("no projections: {document:#}"))
            .iter()
            .map(|entry| {
                (
                    entry["name"].as_str().unwrap().to_owned(),
                    entry["status"].as_str().unwrap().to_owned(),
                    entry["killer"].clone(),
                )
            })
            .collect()
    }

    /// A waived program's kill under each listed projection (`search::waived`, `[[projection]]`):
    /// after a projection's O part kills nothing, its waived programs are judged by the one
    /// decision under its view: the mutant's answer differs under it and the ruling does not hold
    /// of the mutant's ends as its cells show them. So the multiplying mutant, which ends `1 + 2`
    /// in `<k> 2 </k>` against the ruling's `<k> 4 </k>`, is killed by the waived `sum` under
    /// `default` (the row's own), `k` (its `<k>` differs, and misses the ruling there too) and
    /// `sum` (the search's own view on a domain holding no program of O), and survives `steps`,
    /// under which it agrees: no projection reads `killed` where its view tells nothing apart, and
    /// none reads `survived` where it does. Beside a counting program that kills the row (`one`),
    /// first-kill runs no waived program for the row, and the projection `sum`, whose domain holds
    /// none of O, still has the waived program's kill, as `--full` does; the row has no
    /// `waiver_fixes`. A mutant whose ends meet the ruling (`<k> 4 </k>`) is a candidate fix under
    /// every view: no projection is killed by it. Cold and warm runs agree.
    #[test]
    #[ignore = "kink"]
    fn a_waived_program_kills_under_each_projection_by_its_view() {
        use kink_campaign::ScheduleMode;
        use kink_flow::search::RunOptions;
        let sum = serde_json::json!("cases/sum.toml");
        let one = serde_json::json!("cases/one.toml");
        let status = |name: &str, status: &str, killer: &Value| {
            (name.to_owned(), status.to_owned(), killer.clone())
        };
        let none = Value::Null;
        for (name, counting) in [("projected-waived", false), ("projected-counted", true)] {
            let sum_case = case("1 + 2", "ends = [\"<k> 4 </k>\"]");
            let choice_case = case("choose", "ends = [\"<k> 1 </k>\", \"<k> 2 </k>\"]");
            let one_case = case("1 + 1", "ends = [\"<k> 2 </k>\"]");
            let mut cases = vec![
                ("sum.toml", sum_case.as_str()),
                ("choice.toml", &choice_case),
            ];
            if counting {
                cases.push(("one.toml", &one_case));
            }
            let dir = flow(
                name,
                "",
                &format!("{PROJECTIONS}{}", gap("sum.toml", "<k> 3 </k>")),
                &cases,
            );
            let row_killer = if counting { &one } else { &sum };
            let k_killer = if counting { &one } else { &sum };
            let expected = vec![
                status("default", "killed", row_killer),
                status("k", "killed", k_killer),
                status("steps", "survived", &none),
                status("sum", "killed", &sum),
            ];
            for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
                for pass in ["cold", "warm"] {
                    let options = RunOptions {
                        schedule,
                        ..RunOptions::default()
                    };
                    let (document, _) = run_with(&dir, MULTIPLIED, options);
                    let row = &document["mutations"][0];
                    assert_eq!(
                        (&row["status"], &row["killer"], row.get("waiver_fixes")),
                        (&serde_json::json!("killed"), row_killer, None),
                        "{name} {schedule:?} {pass}: {document:#}"
                    );
                    assert_eq!(
                        projection_statuses(&document),
                        expected,
                        "{name} {schedule:?} {pass}: {document:#}"
                    );
                }
            }
            if !counting {
                // A candidate fix under every view: `<k> 4 </k>` meets the ruling, as the `k`
                // projection sees it too; `steps` agrees.
                let (document, _) = run_with(&dir, ONE_MORE, RunOptions::default());
                let row = &document["mutations"][0];
                assert_eq!(
                    (&row["status"], &row["waiver_fixes"]),
                    (&serde_json::json!("survived"), &serde_json::json!([sum])),
                    "{document:#}"
                );
                assert!(
                    projection_statuses(&document)
                        .iter()
                        .all(|(_, status, _)| status != "killed"),
                    "{document:#}"
                );
            }
        }
    }
}
