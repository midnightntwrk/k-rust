//! The reader behind `entryExpectedEnds` (`src/expected_ends.rs`), compiled here on its own: the
//! crate's library links against Node's symbols and has no test harness.

#[path = "../src/expected_ends.rs"]
mod expected_ends;

use std::path::{Path, PathBuf};

use serde_json::{Value, json};

fn ends(text: &str) -> Value {
    let ends = expected_ends::expected_ends("e", text).unwrap_or_else(|error| panic!("{error}"));
    serde_json::from_str(&expected_ends::to_json(ends.as_deref())).unwrap()
}

fn error(text: &str) -> String {
    match expected_ends::expected_ends("e", text) {
        Ok(ends) => panic!(
            "expected an error, got {}",
            expected_ends::to_json(ends.as_deref())
        ),
        Err(error) => error,
    }
}

fn assert_error(text: &str, parts: &[&str]) {
    let error = error(text);
    assert!(error.starts_with("e: "), "{error}");
    for part in parts {
        assert!(error.contains(part), "{error:?} does not contain {part:?}");
    }
}

fn strict(kind: &str, ids: &[&str], finals: usize) -> Value {
    json!({ "assignment": null, "kind": kind, "ids": ids, "finals": finals })
}

#[test]
fn finals_end_counts_its_patterns() {
    let text = r#"
[ruling.kore.end]
finals = ['Lblc{}()', '''\and{SortS{}}(Lblb{}(), \not{SortS{}}(Lbla{}()))''']
"#;
    assert_eq!(ends(text), json!([strict("finals", &[], 2)]));
}

#[test]
fn empty_finals_end_has_none() {
    assert_eq!(
        ends("[ruling.kore.end]\nfinals = []\n"),
        json!([strict("finals", &[], 0)])
    );
}

#[test]
fn open_end_as_one_string_is_a_set_of_one() {
    assert_eq!(
        ends("[ruling.kore.end]\nopen = \"kk:t03-a\"\n"),
        json!([strict("open", &["kk:t03-a"], 0)])
    );
}

#[test]
fn open_end_as_a_list_keeps_written_order() {
    assert_eq!(
        ends("[ruling.kore.end]\nopen = [\"kk:t9-z\", \"kk:t1-a\", \"kk:t5-m\"]\n"),
        json!([strict("open", &["kk:t9-z", "kk:t1-a", "kk:t5-m"], 0)])
    );
}

#[test]
fn nomodel_refused_and_unsupported_ends_give_their_one_name() {
    assert_eq!(
        ends("[ruling.kore.end]\nnomodel = \"kk:t1-a\"\n"),
        json!([strict("nomodel", &["kk:t1-a"], 0)])
    );
    assert_eq!(
        ends("[ruling.kore.end]\nrefused = \"kk:t2-b\"\n"),
        json!([strict("refused", &["kk:t2-b"], 0)])
    );
    assert_eq!(
        ends("[ruling.kore.end]\nunsupported = \"KK-12\"\n"),
        json!([strict("unsupported", &["KK-12"], 0)])
    );
}

#[test]
fn default_end_is_a_second_record_under_its_readings() {
    let text = r#"
[ruling.kore.end]
open = ["kk:t1-a", "kk:t2-b"]

[ruling.kore.default_end]
finals = []
readings = { second = "y", first = "x" }
"#;
    assert_eq!(
        ends(text),
        json!([
            strict("open", &["kk:t1-a", "kk:t2-b"], 0),
            { "assignment": { "first": "x", "second": "y" }, "kind": "finals", "ids": [], "finals": 0 },
        ])
    );
    let text = r#"
[ruling.kore.end]
open = ["kk:t1-a", "kk:t2-b"]

[ruling.kore.default_end]
open = "kk:t2-b"
readings = { first = "x" }
"#;
    assert_eq!(
        ends(text)[1],
        json!({ "assignment": { "first": "x" }, "kind": "open", "ids": ["kk:t2-b"], "finals": 0 })
    );
}

#[test]
fn no_end_stated_is_null_and_the_empty_end_is_a_record() {
    // No `[ruling.kore.end]`: no end, `null`, never a list.
    assert_eq!(ends(""), Value::Null);
    assert_eq!(
        ends("[ruling]\nstatus = \"settled\"\nfinals = [\"a\"]\n"),
        Value::Null
    );
    assert_eq!(
        ends("[ruling.kore]\nstatement = \"s\"\nopen = [\"kk:t1-a\"]\n"),
        Value::Null
    );
    // Contrast, differing only in the stated end: the empty end, no final, is one strict record.
    assert_eq!(
        ends("[ruling.kore]\nstatement = \"s\"\n[ruling.kore.end]\nfinals = []\n"),
        json!([strict("finals", &[], 0)])
    );
}

#[test]
fn unreadable_or_invalid_entry_is_an_error() {
    let missing = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("no-such-entry");
    let error = expected_ends::read_entry_dir(&missing).unwrap_err();
    assert!(
        error.contains("no-such-entry") && error.contains("cannot read entry.toml"),
        "{error}"
    );
    assert_error("[ruling.kore.end\nfinals = []\n", &["not valid TOML"]);
}

#[test]
fn end_needs_exactly_one_known_key() {
    assert_error("[ruling.kore.end]\n", &["[ruling.kore.end]", "0 end keys"]);
    assert_error(
        "[ruling.kore.end]\nfinals = []\nrefused = \"kk:t1-a\"\n",
        &["[ruling.kore.end]", "2 end keys"],
    );
    assert_error(
        "[ruling.kore.end]\nfinal = []\n",
        &["[ruling.kore.end]", "unknown key \"final\""],
    );
    assert_error(
        "[ruling.kore.end]\nreadings = { a = \"b\" }\n",
        &["[ruling.kore.end]", "unknown key \"readings\""],
    );
}

#[test]
fn values_of_the_wrong_type_are_errors() {
    assert_error("[ruling]\nkore = 1\n", &["[ruling.kore]", "not a table"]);
    assert_error(
        "[ruling.kore]\nend = \"open\"\n",
        &["[ruling.kore.end]", "not a table"],
    );
    assert_error(
        "[ruling.kore.end]\nfinals = 'Lblc{}()'\n",
        &["finals", "not an array"],
    );
    assert_error(
        "[ruling.kore.end]\nfinals = [1]\n",
        &["finals[0]", "not a string"],
    );
    assert_error(
        "[ruling.kore.end]\nopen = 3\n",
        &["open", "not a string or an array"],
    );
    assert_error(
        "[ruling.kore.end]\nopen = [\"kk:t1-a\", 2]\n",
        &["open[1]", "not a string"],
    );
    assert_error(
        "[ruling.kore.end]\nnomodel = [\"kk:t1-a\"]\n",
        &["nomodel", "not a string"],
    );
    assert_error(
        "[ruling.kore.end]\nrefused = true\n",
        &["refused", "not a string"],
    );
    assert_error(
        "[ruling.kore.end]\nunsupported = 7\n",
        &["unsupported", "not a string"],
    );
}

#[test]
fn open_list_must_be_non_empty_and_without_repeats() {
    assert_error("[ruling.kore.end]\nopen = []\n", &["open is an empty list"]);
    assert_error(
        "[ruling.kore.end]\nopen = [\"kk:t1-a\", \"kk:t2-b\", \"kk:t1-a\"]\n",
        &["\"kk:t1-a\" twice"],
    );
    assert_error(
        "[ruling.kore.end]\nopen = \"kk:t1-a\"\n[ruling.kore.default_end]\nopen = [\"kk:t1-a\", \"kk:t1-a\"]\nreadings = {}\n",
        &["[ruling.kore.default_end]", "twice"],
    );
}

#[test]
fn malformed_finals_pattern_names_its_end_and_index() {
    assert_error(
        "[ruling.kore.end]\nfinals = ['Lblc{}()', 'Lblc{}(']\n",
        &["[ruling.kore.end]", "finals[1]", "not a KORE pattern"],
    );
    let text = r#"
[ruling.kore.end]
open = "kk:t1-a"

[ruling.kore.default_end]
finals = ['\and{SortS{}}(']
readings = { first = "x" }
"#;
    assert_error(
        text,
        &[
            "[ruling.kore.default_end]",
            "finals[0]",
            "not a KORE pattern",
        ],
    );
}

#[test]
fn default_end_stands_only_beside_an_open_end() {
    assert_error(
        "[ruling.kore.end]\nfinals = []\n[ruling.kore.default_end]\nfinals = []\nreadings = { a = \"b\" }\n",
        &["beside a finals end"],
    );
    assert_error(
        "[ruling.kore.default_end]\nfinals = []\nreadings = { a = \"b\" }\n",
        &["[ruling.kore.default_end] stands with no [ruling.kore.end]"],
    );
}

#[test]
fn default_end_needs_readings_and_exactly_one_end_key() {
    let open = "[ruling.kore.end]\nopen = \"kk:t1-a\"\n[ruling.kore.default_end]\n";
    assert_error(&format!("{open}finals = []\n"), &["has no readings"]);
    assert_error(
        &format!("{open}finals = []\nreadings = \"a\"\n"),
        &["readings", "not a table"],
    );
    assert_error(
        &format!("{open}readings = {{ a = \"b\" }}\n"),
        &["[ruling.kore.default_end]", "0 end keys"],
    );
    assert_error(
        &format!("{open}finals = []\nnomodel = \"kk:t2-b\"\nreadings = {{ a = \"b\" }}\n"),
        &["[ruling.kore.default_end]", "2 end keys"],
    );
    assert_error(
        &format!("{open}finals = []\nreadings = {{ a = 1 }}\n"),
        &["readings.a", "not a string"],
    );
}

fn catalogue() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore")
}

fn catalogue_ends(relative: &str) -> Value {
    let json = expected_ends::read_entry_dir(&catalogue().join(relative))
        .unwrap_or_else(|error| panic!("{error}"));
    println!("{relative}: {json}");
    serde_json::from_str(&json).unwrap()
}

#[test]
fn catalogue_entries_give_their_ends() {
    assert_eq!(
        catalogue_ends("cases/c08-undef-rhs-blocks"),
        json!([
            strict(
                "open",
                &[
                    "kk:t03-applied-rule-blocks",
                    "kk:t397-functional-attribute-alone",
                    "kk:t439-kompiled-start",
                ],
                0,
            ),
            {
                "assignment": {
                    "functional-attribute-meaning": "functional-axiom",
                    "rule-blocks-with-undefined-result": "applied-blocks",
                    "start-counter": "initializer-value",
                },
                "kind": "finals",
                "ids": [],
                "finals": 0,
            },
        ])
    );
    // c01's ruling states its finals in `def.k`'s syntax only; it has no `[ruling.kore.end]`.
    assert_eq!(catalogue_ends("cases/c01-fn-prio"), Value::Null);
    assert_eq!(
        catalogue_ends("texts/t420-priority-numerals"),
        json!([strict("finals", &[], 1)])
    );
    assert_eq!(
        catalogue_ends("texts/t412-ill-sorted-application"),
        json!([strict("refused", &["kk:t412-ill-sorted-application"], 0)])
    );
}

#[test]
fn every_catalogue_entry_reads() {
    let mut with_end = 0;
    for kind in ["cases", "texts"] {
        let mut dirs: Vec<PathBuf> = std::fs::read_dir(catalogue().join(kind))
            .unwrap()
            .map(|dir| dir.unwrap().path())
            .filter(|dir| dir.join("entry.toml").is_file())
            .collect();
        dirs.sort();
        for dir in dirs {
            let json =
                expected_ends::read_entry_dir(&dir).unwrap_or_else(|error| panic!("{error}"));
            if json != "null" {
                println!("{}: {json}", dir.file_name().unwrap().to_string_lossy());
                with_end += 1;
            }
        }
    }
    assert!(with_end > 0);
}

fn control(text: &str) -> Value {
    let end = expected_ends::control_end("c", text).unwrap_or_else(|error| panic!("{error}"));
    serde_json::from_str(&expected_ends::control_end_json(&end)).unwrap()
}

fn control_error(text: &str, parts: &[&str]) {
    let error = match expected_ends::control_end("c", text) {
        Ok(end) => panic!(
            "expected an error, got {}",
            expected_ends::control_end_json(&end)
        ),
        Err(error) => error,
    };
    assert!(error.starts_with("c: "), "{error}");
    for part in parts {
        assert!(error.contains(part), "{error:?} does not contain {part:?}");
    }
}

#[test]
fn control_end_is_read_under_each_assignment_its_readings_name() {
    let end = "module = \"M\"\nargument = \"a\"\n";
    // No `readings`: the strict run's end, its hypotheses null.
    assert_eq!(
        control(&format!("{end}[end]\nfinals = ['Lblb{{}}()']\n")),
        json!({ "hypotheses": null, "kind": "finals", "ids": [], "finals": 1 })
    );
    // One hypothesis, then another: each end under the assignment its readings name, the ids
    // whole and in written order.
    assert_eq!(
        control(&format!(
            "{end}readings = [\"kk:t1-a#first\"]\n[end]\nfinals = []\n"
        )),
        json!({ "hypotheses": ["kk:t1-a#first"], "kind": "finals", "ids": [], "finals": 0 })
    );
    assert_eq!(
        control(&format!(
            "{end}readings = [\"kk:t2-b#y\", \"kk:t1-a#second\"]\n[end]\nfinals = ['Lbld{{}}()']\n"
        )),
        json!({ "hypotheses": ["kk:t2-b#y", "kk:t1-a#second"], "kind": "finals", "ids": [], "finals": 1 })
    );
    // An empty list is kept as written, apart from an absent key.
    assert_eq!(
        control(&format!("{end}readings = []\n[end]\nopen = \"kk:t1-a\"\n"))["hypotheses"],
        json!([])
    );
}

#[test]
fn control_end_toml_is_refused_where_it_states_no_end_or_another_key() {
    control_error("module = \"M\"\n", &["states no [end]"]);
    control_error(
        "module = \"M\"\n[end]\nfinals = []\n[default_end]\nfinals = []\n",
        &["unknown key \"default_end\""],
    );
    control_error("[end]\nfinal = []\n", &["[end]", "unknown key \"final\""]);
    control_error(
        "[end]\nfinals = ['Lblb{}(']\n",
        &["[end]", "finals[0]", "not a KORE pattern"],
    );
    control_error(
        "readings = \"kk:t1-a#x\"\n[end]\nfinals = []\n",
        &["readings", "not an array"],
    );
    control_error(
        "readings = [1]\n[end]\nfinals = []\n",
        &["readings[0]", "not a string"],
    );
    control_error(
        "readings = [\"kk:t1-a#x\", \"kk:t1-a#x\"]\n[end]\nfinals = []\n",
        &["\"kk:t1-a#x\" twice"],
    );
    let missing = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("no-such-control");
    let error = expected_ends::read_control_dir(&missing).unwrap_err();
    assert!(
        error.contains("no-such-control") && error.contains("cannot read end.toml"),
        "{error}"
    );
}

fn control_dir_end(name: &str) -> Value {
    let json = expected_ends::read_control_dir(&catalogue().join("native/controls").join(name))
        .unwrap_or_else(|error| panic!("{error}"));
    serde_json::from_str(&json).unwrap()
}

#[test]
fn native_controls_give_their_ends() {
    assert_eq!(
        control_dir_end("c1-t409-alone"),
        json!({ "hypotheses": null, "kind": "finals", "ids": [], "finals": 1 })
    );
    assert_eq!(
        control_dir_end("c19-two-open-points"),
        json!({
            "hypotheses": null,
            "kind": "open",
            "ids": ["kk:t03-applied-rule-blocks", "kk:t425-eq-owise-beside-another-priority"],
            "finals": 0,
        })
    );
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(catalogue().join("native/controls"))
        .unwrap()
        .map(|dir| dir.unwrap().path())
        .filter(|dir| dir.join("end.toml").is_file())
        .collect();
    dirs.sort();
    assert!(!dirs.is_empty());
    for dir in dirs {
        let json = expected_ends::read_control_dir(&dir).unwrap_or_else(|error| panic!("{error}"));
        println!("{}: {json}", dir.file_name().unwrap().to_string_lossy());
    }
}
