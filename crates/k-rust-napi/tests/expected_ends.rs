//! The reader behind `entryExpectedEnds` (`src/expected_ends.rs`), compiled here on its own: the
//! crate's library links against Node's symbols and has no test harness.

#[path = "../src/expected_ends.rs"]
mod expected_ends;

use std::path::{Path, PathBuf};

use k_rust::kore::{
    ast::Pattern, json as kore_json, parser::parse_pattern, printer::Printer as KorePrinter,
};
use serde_json::{Value, json};

fn ends(text: &str) -> Value {
    let ends = expected_ends::expected_ends("e", text).unwrap_or_else(|error| panic!("{error}"));
    serde_json::from_str(&expected_ends::to_json(ends.as_deref()).unwrap()).unwrap()
}

fn error(text: &str) -> String {
    match expected_ends::expected_ends("e", text) {
        Ok(ends) => panic!(
            "expected an error, got {:?}",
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

/// A final as an end record gives it: the pattern k-rust's KORE parser reads from `source`, as its
/// canonical text at the binding's default width and its KORE JSON v1 document.
fn serialized(source: &str) -> Value {
    let pattern = parse_pattern(source).unwrap();
    json!({
        "text": KorePrinter::pretty(100).print_pattern(&pattern),
        "kore": serde_json::from_str::<Value>(&kore_json::to_string(&pattern).unwrap()).unwrap(),
    })
}

fn strict(kind: &str, ids: &[&str], finals: &[&str]) -> Value {
    let patterns: Vec<Value> = finals.iter().map(|source| serialized(source)).collect();
    json!({
        "assignment": null,
        "kind": kind,
        "ids": ids,
        "finals": finals.len(),
        "patterns": patterns,
    })
}

/// Each final of a record read back: its `kore` by k-rust's KORE JSON reader and its `text` by its
/// KORE parser, which must give one pattern.
fn read_back(record: &Value) -> Vec<Pattern> {
    record["patterns"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pattern| {
            let from_json = kore_json::from_str(&pattern["kore"].to_string()).unwrap();
            let from_text = parse_pattern(pattern["text"].as_str().unwrap()).unwrap();
            assert_eq!(from_json, from_text);
            from_json
        })
        .collect()
}

#[test]
fn finals_end_gives_its_patterns_in_written_order() {
    let first = "Lblc{}()";
    let second = r"\and{SortS{}}(Lblb{}(), \not{SortS{}}(Lbla{}()))";
    let text = format!("[ruling.kore.end]\nfinals = ['{first}', '''{second}''']\n");
    let records = ends(&text);
    assert_eq!(records, json!([strict("finals", &[], &[first, second])]));
    assert_eq!(
        read_back(&records[0]),
        [
            parse_pattern(first).unwrap(),
            parse_pattern(second).unwrap()
        ]
    );
    // Contrast: the same finals in the other order give the patterns in that order.
    let text = format!("[ruling.kore.end]\nfinals = ['''{second}''', '{first}']\n");
    assert_eq!(
        ends(&text),
        json!([strict("finals", &[], &[second, first])])
    );
}

/// A final is KORE text, so the string literal grammar holds of it (`kore-syntax.md`:17-29): a
/// literal that writes U+00E9 as itself makes it no KORE text, refused naming the end, the index,
/// the entry and the character. The contrast is the code point written as an escape, which is a
/// final. Both TOML strings are literal ones, which keep the escape's backslash as written.
#[test]
fn a_final_whose_literal_writes_a_raw_non_ascii_character_is_refused() {
    let raw = format!(r#"\dv{{SortString{{}}}}("caf{}")"#, '\u{e9}');
    assert_error(
        &format!("[ruling.kore.end]\nfinals = ['Lblc{{}}()', '{raw}']\n"),
        &[
            "[ruling.kore.end] finals[1] is not a KORE pattern",
            "invalid KORE (kk:t492-raw-non-ascii-literal): pattern node 1:",
            "U+00E9",
            "kore-syntax.md:323",
        ],
    );
    let escaped = r#"\dv{SortString{}}("caf\xe9")"#;
    assert_eq!(
        ends(&format!("[ruling.kore.end]\nfinals = ['{escaped}']\n")),
        json!([strict("finals", &[], &[escaped])])
    );
}

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("test/fixtures/entries")
        .join(name)
}

fn fixture_ends(name: &str) -> Value {
    let json =
        expected_ends::read_entry_dir(&fixture(name)).unwrap_or_else(|error| panic!("{error}"));
    serde_json::from_str(&json).unwrap()
}

/// The fixture entries the TypeScript test reads through the binding give these ends.
#[test]
fn fixture_entries_give_their_ends() {
    let final_kore = std::fs::read_to_string(fixture("final-pattern").join("final.kore")).unwrap();
    let records = fixture_ends("final-pattern");
    assert_eq!(
        records,
        json!([strict("finals", &[], &[final_kore.trim_end()])])
    );
    assert_eq!(
        read_back(&records[0]),
        [parse_pattern(&final_kore).unwrap()]
    );
    // No `[ruling]`: no stated end. Contrast: a ruling stating the empty end is one record.
    assert_eq!(fixture_ends("no-ruling"), Value::Null);
    assert_eq!(
        fixture_ends("no-status"),
        json!([strict("finals", &[], &[])])
    );
    let error = expected_ends::read_entry_dir(&fixture("malformed-final")).unwrap_err();
    assert!(
        error.contains("malformed-final")
            && error.contains("[ruling.kore.end] finals[1] is not a KORE pattern"),
        "{error}"
    );
}

#[test]
fn empty_finals_end_has_none() {
    assert_eq!(
        ends("[ruling.kore.end]\nfinals = []\n"),
        json!([strict("finals", &[], &[])])
    );
}

#[test]
fn open_end_as_one_string_is_a_set_of_one() {
    assert_eq!(
        ends("[ruling.kore.end]\nopen = \"kk:t03-a\"\n"),
        json!([strict("open", &["kk:t03-a"], &[])])
    );
}

#[test]
fn open_end_as_a_list_keeps_written_order() {
    assert_eq!(
        ends("[ruling.kore.end]\nopen = [\"kk:t9-z\", \"kk:t1-a\", \"kk:t5-m\"]\n"),
        json!([strict("open", &["kk:t9-z", "kk:t1-a", "kk:t5-m"], &[])])
    );
}

#[test]
fn refused_and_unsupported_ends_give_their_one_name() {
    assert_eq!(
        ends("[ruling.kore.end]\nrefused = \"kk:t2-b\"\n"),
        json!([strict("refused", &["kk:t2-b"], &[])])
    );
    assert_eq!(
        ends("[ruling.kore.end]\nunsupported = \"KK-12\"\n"),
        json!([strict("unsupported", &["KK-12"], &[])])
    );
}

/// A nomodel end is a set of entry ids, a singleton included (a8's ruling NOMODELSET), written as
/// an array: its ids are given sorted by code point, so two writings of one set in two orders
/// read alike. The transitional plain string reads as the one-element set, the same record as the
/// one-element array.
#[test]
fn a_nomodel_end_is_a_set_of_entry_ids() {
    assert_eq!(
        ends("[ruling.kore.end]\nnomodel = [\"kk:t1-a\"]\n"),
        json!([strict("nomodel", &["kk:t1-a"], &[])])
    );
    assert_eq!(
        ends("[ruling.kore.end]\nnomodel = \"kk:t1-a\"\n"),
        json!([strict("nomodel", &["kk:t1-a"], &[])])
    );
    let union = json!([strict("nomodel", &["kk:t12-a", "kk:t9-b"], &[])]);
    assert_eq!(
        ends("[ruling.kore.end]\nnomodel = [\"kk:t9-b\", \"kk:t12-a\"]\n"),
        union
    );
    assert_eq!(
        ends("[ruling.kore.end]\nnomodel = [\"kk:t12-a\", \"kk:t9-b\"]\n"),
        union
    );
}

/// A nomodel end names at least one entry, each once: an empty array and a repeated id are
/// refused, naming the cause. The contrasts, one id and two distinct ones, read
/// (`a_nomodel_end_is_a_set_of_entry_ids`).
#[test]
fn a_nomodel_end_of_no_entry_or_a_repeated_one_is_refused() {
    assert_error(
        "[ruling.kore.end]\nnomodel = []\n",
        &["nomodel", "empty array"],
    );
    assert_error(
        "[ruling.kore.end]\nnomodel = [\"kk:t1-a\", \"kk:t2-b\", \"kk:t1-a\"]\n",
        &["nomodel", "\"kk:t1-a\" twice"],
    );
    assert_error(
        "[ruling.kore.end]\nnomodel = [\"kk:t1-a\", 2]\n",
        &["nomodel[1]", "not a string"],
    );
    assert_error(
        "[ruling.kore.end]\nnomodel = 3\n",
        &["nomodel", "not an array of entry ids"],
    );
}

/// An `unwritable` end gives its entry as its one id and its sort as written, under `sort`, a key
/// only this end's record carries; a control block of that end gives the same.
#[test]
fn unwritable_end_gives_its_entry_and_sort() {
    let unwritable = json!({
        "assignment": null,
        "kind": "unwritable",
        "ids": ["kk:t501-map-difference-removeall"],
        "sort": "SortMap{}",
        "finals": 0,
        "patterns": [],
    });
    assert_eq!(
        ends(
            "[ruling.kore.end]\nunwritable = { sort = \"SortMap{}\", entry = \"kk:t501-map-difference-removeall\" }\n"
        ),
        json!([unwritable])
    );
    let control_text = "[[end]]\nunwritable = { entry = \"kk:t503-set-difference-intersection\", sort = \"SortSet{}\" }\n";
    assert_eq!(
        control(control_text, &[]),
        json!({
            "hypotheses": null,
            "kind": "unwritable",
            "ids": ["kk:t503-set-difference-intersection"],
            "finals": 0,
            "sort": "SortSet{}",
        })
    );
    assert_eq!(
        control_entry_ends(control_text)[0]["sort"],
        json!("SortSet{}")
    );
}

/// An `unwritable` end is a table of exactly `sort` and `entry`, each a string.
#[test]
fn malformed_unwritable_end_is_refused() {
    assert_error(
        "[ruling.kore.end]\nunwritable = \"kk:t501-map-difference-removeall\"\n",
        &["unwritable is a string", "not a table of sort and entry"],
    );
    assert_error(
        "[ruling.kore.end]\nunwritable = { sort = \"SortMap{}\" }\n",
        &["unwritable has no entry"],
    );
    assert_error(
        "[ruling.kore.end]\nunwritable = { entry = \"kk:t501-map-difference-removeall\" }\n",
        &["unwritable has no sort"],
    );
    assert_error(
        "[ruling.kore.end]\nunwritable = { sort = \"SortMap{}\", entry = \"kk:t1-a\", ticket = \"KK-X\" }\n",
        &["unwritable has the unknown key \"ticket\""],
    );
    assert_error(
        "[ruling.kore.end]\nunwritable = { sort = 3, entry = \"kk:t1-a\" }\n",
        &["unwritable.sort", "not a string"],
    );
    assert_error(
        "[ruling.kore.end]\nunwritable = { sort = \"SortMap{}\", entry = [\"kk:t1-a\"] }\n",
        &["unwritable.entry", "not a string"],
    );
}

/// An `undetermined` end gives its entry as its one id and no `sort`; a control block of that end
/// gives the same.
#[test]
fn undetermined_end_gives_its_entry() {
    assert_eq!(
        ends("[ruling.kore.end]\nundetermined = { entry = \"kk:t423-models-disagree\" }\n"),
        json!([strict("undetermined", &["kk:t423-models-disagree"], &[])])
    );
    let control_text = "[[end]]\nundetermined = { entry = \"kk:t423-models-disagree\" }\n";
    assert_eq!(
        control(control_text, &[]),
        json!({
            "hypotheses": null,
            "kind": "undetermined",
            "ids": ["kk:t423-models-disagree"],
            "finals": 0,
        })
    );
    assert_eq!(
        control_entry_ends(control_text),
        json!([strict("undetermined", &["kk:t423-models-disagree"], &[])])
    );
}

/// An `undetermined` end is a table of exactly `entry`, a string.
#[test]
fn malformed_undetermined_end_is_refused() {
    assert_error(
        "[ruling.kore.end]\nundetermined = \"kk:t423-models-disagree\"\n",
        &["undetermined is a string", "not a table of entry"],
    );
    assert_error(
        "[ruling.kore.end]\nundetermined = {}\n",
        &["undetermined has no entry"],
    );
    assert_error(
        "[ruling.kore.end]\nundetermined = { entry = \"kk:t1-a\", sort = \"SortMap{}\" }\n",
        &["undetermined has the unknown key \"sort\""],
    );
    assert_error(
        "[ruling.kore.end]\nundetermined = { entry = 7 }\n",
        &["undetermined.entry", "not a string"],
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
            strict("open", &["kk:t1-a", "kk:t2-b"], &[]),
            { "assignment": { "first": "x", "second": "y" }, "kind": "finals", "ids": [], "finals": 0, "patterns": [] },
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
        json!({ "assignment": { "first": "x" }, "kind": "open", "ids": ["kk:t2-b"], "finals": 0, "patterns": [] })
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
        json!([strict("finals", &[], &[])])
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

#[path = "../../k-rust/tests/support/kore_root.rs"]
mod kore_root;

fn catalogue() -> PathBuf {
    kore_root::kore_root()
}

/// The frozen copies of krs catalogue entries (`catalogue`) and native controls (`controls`),
/// copied at c21cb6e922, so that a krs decision moving an end does not move a test of the reader.
fn frozen() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("test/fixtures")
}

fn catalogue_ends(relative: &str) -> Value {
    let json = expected_ends::read_entry_dir(&frozen().join("catalogue").join(relative))
        .unwrap_or_else(|error| panic!("{error}"));
    println!("{relative}: {json}");
    serde_json::from_str(&json).unwrap()
}

/// The entries read here are frozen copies under `test/fixtures/catalogue` (see [`frozen`]), so
/// that krs decisions do not move this test of the reader.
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
                &[],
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
                "patterns": [],
            },
        ])
    );
    // t01 states a `[ruling]` and a `[ruling.kore]` but no `[ruling.kore.end]`.
    assert_eq!(catalogue_ends("texts/t01-rule-applies"), Value::Null);
    assert_eq!(
        catalogue_ends("texts/t420-priority-numerals"),
        json!([strict("finals", &[], &["Lblc{}()"])])
    );
    assert_eq!(
        catalogue_ends("texts/t412-ill-sorted-application"),
        json!([strict("refused", &["kk:t412-ill-sorted-application"], &[])])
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

fn ids(readings: &[&str]) -> Vec<String> {
    readings.iter().map(|id| (*id).to_owned()).collect()
}

/// The end of the control text `text` under the set `readings`, as the JSON record.
fn control(text: &str, readings: &[&str]) -> Value {
    let ends = expected_ends::control_ends("c", text).unwrap_or_else(|error| panic!("{error}"));
    let end = expected_ends::control_end_under("c", &ends.blocks, &ids(readings))
        .unwrap_or_else(|error| panic!("{error}"));
    serde_json::from_str(&expected_ends::control_end_json(end)).unwrap()
}

/// The ends of the control text `text` in an entry's shape, as the JSON list `to_json` gives.
fn control_entry_ends(text: &str) -> Value {
    let ends = expected_ends::control_ends("c", text).unwrap_or_else(|error| panic!("{error}"));
    let ends = ends.expected_ends();
    serde_json::from_str(&expected_ends::to_json(Some(ends.as_slice())).unwrap()).unwrap()
}

fn control_error(text: &str, readings: &[&str], parts: &[&str]) {
    let read = expected_ends::control_ends("c", text).and_then(|ends| {
        expected_ends::control_end_under("c", &ends.blocks, &ids(readings))
            .map(expected_ends::control_end_json)
    });
    let error = match read {
        Ok(json) => panic!("expected an error, got {json}"),
        Err(error) => error,
    };
    assert!(error.starts_with("c: "), "{error}");
    for part in parts {
        assert!(error.contains(part), "{error:?} does not contain {part:?}");
    }
}

const CONTROL_HEAD: &str = "module = \"M\"\nargument = \"a\"\n";

#[test]
fn control_end_is_the_block_under_the_set_of_readings_asked_for() {
    let text = format!(
        "{CONTROL_HEAD}[[end]]\nopen = \"kk:t1-a\"\n\
         [[end]]\nreadings = [\"kk:t1-a#first\"]\nfinals = []\n\
         [[end]]\nreadings = [\"kk:t2-b#y\", \"kk:t1-a#second\"]\nfinals = ['Lbld{{}}()']\n\
         [[end]]\nreadings = [\"kk:t1-a#first\", \"kk:t1-a#second\"]\nunsupported = \"KK-READINGS-INADMISSIBLE\"\n"
    );
    // No readings: the strict block, its hypotheses null.
    assert_eq!(
        control(&text, &[]),
        json!({ "hypotheses": null, "kind": "open", "ids": ["kk:t1-a"], "finals": 0 })
    );
    // One hypothesis: its block, the id whole.
    assert_eq!(
        control(&text, &["kk:t1-a#first"]),
        json!({ "hypotheses": ["kk:t1-a#first"], "kind": "finals", "ids": [], "finals": 0 })
    );
    // Two, asked for in the other order: one set, the block's ids in written order.
    assert_eq!(
        control(&text, &["kk:t1-a#second", "kk:t2-b#y"]),
        json!({ "hypotheses": ["kk:t2-b#y", "kk:t1-a#second"], "kind": "finals", "ids": [], "finals": 1 })
    );
    // A block that states its readings inadmissible: its unsupported end, the ticket its one id.
    assert_eq!(
        control(&text, &["kk:t1-a#second", "kk:t1-a#first"]),
        json!({
            "hypotheses": ["kk:t1-a#first", "kk:t1-a#second"],
            "kind": "unsupported",
            "ids": ["KK-READINGS-INADMISSIBLE"],
            "finals": 0,
        })
    );
    // An id of another form is opaque: compared whole.
    let floated = format!(
        "{CONTROL_HEAD}[[end]]\nfinals = []\n[[end]]\nreadings = [\"kk:t1-a/p2#x\"]\nfinals = []\n"
    );
    assert_eq!(
        control(&floated, &["kk:t1-a/p2#x"])["hypotheses"],
        json!(["kk:t1-a/p2#x"])
    );
    control_error(
        &floated,
        &["kk:t1-a#x"],
        &["no [[end]] block under the readings"],
    );
    // A strict block written `readings = []` is kept as written, and is the strict block.
    assert_eq!(
        control(
            &format!("{CONTROL_HEAD}[[end]]\nreadings = []\nopen = \"kk:t1-a\"\n"),
            &[]
        )["hypotheses"],
        json!([])
    );
    // module_absent = true is a key of the file.
    assert_eq!(
        control(
            "module = \"M\"\nmodule_absent = true\n[[end]]\nrefused = \"kk:t462\"\n",
            &[]
        )["kind"],
        json!("refused")
    );
}

#[test]
fn control_end_is_refused_for_a_set_no_block_names() {
    let text = format!(
        "{CONTROL_HEAD}[[end]]\nfinals = []\n[[end]]\nreadings = [\"kk:t1-a#first\"]\nfinals = []\n"
    );
    control_error(
        &text,
        &["kk:t1-a#second"],
        &["no [[end]] block under the readings", "\"kk:t1-a#second\""],
    );
    // A subset or a superset of a block's set is another set.
    control_error(
        &text,
        &["kk:t1-a#first", "kk:t2-b#y"],
        &[
            "no [[end]] block under the readings",
            "\"kk:t1-a#first\"",
            "\"kk:t2-b#y\"",
        ],
    );
    control_error(
        &text,
        &["kk:t1-a#first", "kk:t1-a#first"],
        &["\"kk:t1-a#first\" twice", "readings are a set"],
    );
}

/// A control's `[default_end]` is its strict document's end in default mode, under the registry
/// readings `defaults` names: the entries' shape, the strict block the text's end and
/// `[default_end]` a second record whose `assignment` is `defaults`.
#[test]
fn control_default_end_is_a_second_record_under_its_defaults() {
    // Beside an open strict end, a finals end.
    let text = format!(
        "{CONTROL_HEAD}[[end]]\nopen = \"kk:t1-a\"\n\
         [default_end]\nfinals = ['Lblc{{}}()']\ndefaults = {{ second = \"y\", first = \"x\" }}\n"
    );
    assert_eq!(
        control_entry_ends(&text),
        json!([
            strict("open", &["kk:t1-a"], &[]),
            {
                "assignment": { "first": "x", "second": "y" },
                "kind": "finals",
                "ids": [],
                "finals": 1,
                "patterns": [serialized("Lblc{}()")],
            },
        ])
    );
    // The strict run still chooses the strict block, the text's end.
    assert_eq!(
        control(&text, &[]),
        json!({ "hypotheses": null, "kind": "open", "ids": ["kk:t1-a"], "finals": 0 })
    );
    // Beside an open strict end, a refused end (a decided default with no one end).
    let text = format!(
        "{CONTROL_HEAD}[[end]]\nopen = \"kk:t1-a\"\n\
         [default_end]\nrefused = \"kk:t1-a\"\ndefaults = {{ p = \"r\" }}\n"
    );
    assert_eq!(
        control_entry_ends(&text)[1],
        json!({ "assignment": { "p": "r" }, "kind": "refused", "ids": ["kk:t1-a"], "finals": 0, "patterns": [] })
    );
    // Beside a settled strict end, where a registry departure decides the point the text settles;
    // which row it names is KRS's check, not the reader's.
    let text = format!(
        "{CONTROL_HEAD}[[end]]\nfinals = ['Lbla{{}}()']\n\
         [default_end]\nfinals = ['Lblb{{}}()']\ndefaults = {{ p = \"rest\" }}\n"
    );
    assert_eq!(
        control_entry_ends(&text),
        json!([
            strict("finals", &[], &["Lbla{}()"]),
            {
                "assignment": { "p": "rest" },
                "kind": "finals",
                "ids": [],
                "finals": 1,
                "patterns": [serialized("Lblb{}()")],
            },
        ])
    );
    // A control with no [default_end] has its strict block's end alone, whatever its other blocks.
    let text = format!(
        "{CONTROL_HEAD}[[end]]\nreadings = [\"kk:t1-a#x\"]\nfinals = []\n[[end]]\nopen = \"kk:t1-a\"\n"
    );
    assert_eq!(
        control_entry_ends(&text),
        json!([strict("open", &["kk:t1-a"], &[])])
    );
}

#[test]
fn control_default_end_is_refused_where_malformed() {
    let strict = "module = \"M\"\n[[end]]\nopen = \"kk:t1-a\"\n";
    control_error(
        &format!("{strict}[default_end]\nfinals = []\n"),
        &[],
        &["[default_end] has no defaults"],
    );
    control_error(
        &format!("{strict}[default_end]\nfinals = []\ndefaults = {{}}\n"),
        &[],
        &["[default_end] defaults is an empty table"],
    );
    control_error(
        &format!("{strict}[default_end]\nfinals = []\ndefaults = {{ p = \"\" }}\n"),
        &[],
        &["[default_end] defaults.p is an empty string"],
    );
    control_error(
        &format!("{strict}[default_end]\nfinals = []\ndefaults = {{ p = 1 }}\n"),
        &[],
        &["[default_end] defaults.p is a integer", "not a string"],
    );
    control_error(
        &format!("{strict}[default_end]\nfinals = []\ndefaults = \"p\"\n"),
        &[],
        &["[default_end] defaults is a string", "not a table"],
    );
    // `readings` is an entry's key; a control's default_end names its readings in `defaults`.
    control_error(
        &format!(
            "{strict}[default_end]\nfinals = []\ndefaults = {{ p = \"r\" }}\nreadings = {{ p = \"r\" }}\n"
        ),
        &[],
        &["[default_end] has the unknown key \"readings\""],
    );
    control_error(
        &format!("{strict}[default_end]\ndefaults = {{ p = \"r\" }}\n"),
        &[],
        &["[default_end] has 0 end keys"],
    );
    control_error(
        &format!(
            "{strict}[default_end]\nfinals = []\nopen = \"kk:t1-a\"\ndefaults = {{ p = \"r\" }}\n"
        ),
        &[],
        &["[default_end] has 2 end keys"],
    );
    control_error(
        &format!("default_end = 1\n{strict}"),
        &[],
        &["[default_end] is a integer", "not a table"],
    );
    control_error(
        "module = \"M\"\nmodule_absent = true\n[[end]]\nrefused = \"kk:t462\"\n\
         [default_end]\nfinals = []\ndefaults = { p = \"r\" }\n",
        &[],
        &["[default_end] stands beside module_absent"],
    );
    // The defaults stand in default_end only, never also on the strict block.
    control_error(
        "module = \"M\"\n[[end]]\nopen = \"kk:t1-a\"\ndefaults = { p = \"r\" }\n\
         [default_end]\nfinals = []\ndefaults = { p = \"r\" }\n",
        &[],
        &["[default_end] stands beside defaults on the strict [[end]] block"],
    );
    // A block's own defaults are read as before, an annotation: non-empty, of non-empty readings.
    control_error(
        "module = \"M\"\n[[end]]\nfinals = []\ndefaults = {}\n",
        &[],
        &["end[0] defaults is an empty table"],
    );
}

#[test]
fn control_end_toml_is_refused_where_its_blocks_are_malformed() {
    control_error("module = \"M\"\n", &[], &["states no [[end]] block"]);
    control_error(
        "module = \"M\"\nend = []\n",
        &[],
        &["states no [[end]] block"],
    );
    control_error(
        "module = \"M\"\n[end]\nfinals = []\n",
        &[],
        &["plain [end] table", "[[end]] blocks"],
    );
    control_error("end = 1\n", &[], &["end is a integer", "not an array"]);
    control_error("end = [1]\n", &[], &["end[0] is a integer", "not a table"]);
    control_error(
        "readings = [\"kk:t1-a#x\"]\n[[end]]\nfinals = []\n",
        &[],
        &["unknown key \"readings\""],
    );
    control_error(
        "module = \"M\"\n[[end]]\nfinals = []\n[other]\nfinals = []\n",
        &[],
        &[
            "unknown key \"other\"",
            "module, argument, end, default_end, module_absent, p3 and count_release",
        ],
    );
    // A `[[p3]]` record (a no-model claim with its evidence) states no end: the reader skips it.
    assert_eq!(
        control(
            "module = \"M\"\nargument = \"a\"\n[[end]]\nnomodel = [\"kk:t1-a\"]\n[[p3]]\nnomodel = [\"kk:t1-a\"]\nunder = \"strict\"\nevidence = \"argued\"\n",
            &[],
        ),
        control(
            "module = \"M\"\nargument = \"a\"\n[[end]]\nnomodel = [\"kk:t1-a\"]\n",
            &[]
        ),
    );
    // A `[[count_release]]` record (a rule argued to apply in no model) states no end either.
    assert_eq!(
        control(
            "module = \"M\"\nargument = \"a\"\n[[end]]\nopen = [\"kk:t1-a\"]\n[[count_release]]\nrule = \"r\"\nreason = \"x\"\n",
            &[],
        ),
        control(
            "module = \"M\"\nargument = \"a\"\n[[end]]\nopen = [\"kk:t1-a\"]\n",
            &[]
        ),
    );
    control_error(
        "module_absent = false\n[[end]]\nfinals = []\n",
        &[],
        &["module_absent is written only as true"],
    );
    control_error(
        "[[end]]\nfinal = []\n",
        &[],
        &["end[0]", "unknown key \"final\""],
    );
    control_error(
        "[[end]]\nfinals = []\n[[end]]\nreadings = [\"kk:t1-a#x\"]\nfinals = ['Lblb{}(']\n",
        &[],
        &["end[1]", "finals[0]", "not a KORE pattern"],
    );
    control_error(
        "[[end]]\nfinals = []\nunsupported = \"KK-X\"\n",
        &[],
        &["end[0]", "2 end keys"],
    );
    control_error(
        "[[end]]\nreadings = \"kk:t1-a#x\"\nfinals = []\n",
        &[],
        &["end[0] readings", "not an array"],
    );
    control_error(
        "[[end]]\nreadings = [1]\nfinals = []\n",
        &[],
        &["end[0] readings[0]", "not a string"],
    );
    control_error(
        "[[end]]\nreadings = [\"kk:t1-a#x\", \"kk:t1-a#x\"]\nfinals = []\n",
        &[],
        &["end[0] readings", "\"kk:t1-a#x\" twice"],
    );
    // Exactly one strict block, an empty list strict as an absent key.
    control_error(
        "[[end]]\nfinals = []\n[[end]]\nreadings = []\nopen = \"kk:t1-a\"\n",
        &[],
        &["end[0] and end[1] are both strict"],
    );
    control_error(
        "[[end]]\nreadings = [\"kk:t1-a#x\"]\nfinals = []\n",
        &["kk:t1-a#x"],
        &["no strict [[end]] block"],
    );
    // No set of readings in two blocks, whatever the order written.
    control_error(
        "[[end]]\nfinals = []\n\
         [[end]]\nreadings = [\"kk:t1-a#x\", \"kk:t2-b#y\"]\nfinals = []\n\
         [[end]]\nreadings = [\"kk:t2-b#y\", \"kk:t1-a#x\"]\nfinals = ['Lblb{}()']\n",
        &[],
        &["end[1] and end[2] name one set of readings"],
    );
    let missing = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("no-such-control");
    let error = expected_ends::read_control_dir(&missing, &[]).unwrap_err();
    assert!(
        error.contains("no-such-control") && error.contains("cannot read end.toml"),
        "{error}"
    );
}

fn control_dir_end(name: &str, readings: &[&str]) -> Value {
    let json = expected_ends::read_control_dir(
        &frozen().join("controls").join(name),
        &ids(readings),
    )
    .unwrap_or_else(|error| panic!("{error}"));
    serde_json::from_str(&json).unwrap()
}

/// The named controls are frozen copies under `test/fixtures/controls` (see [`frozen`]), so that
/// krs decisions do not move this test of the reader; the sweep below reads every live control,
/// stating no end of its own.
#[test]
fn native_controls_give_their_ends() {
    assert_eq!(
        control_dir_end("c1-t409-alone", &[]),
        json!({ "hypotheses": null, "kind": "finals", "ids": [], "finals": 1 })
    );
    // c113's strict block is open on one id, written as a string.
    assert_eq!(
        control_dir_end("c113-t407-not-meet-closed", &[]),
        json!({
            "hypotheses": null,
            "kind": "open",
            "ids": ["kk:t407-overload-uncovered"],
            "finals": 0,
        })
    );
    assert_eq!(
        control_dir_end(
            "c75-dd-t03-applied-blocks",
            &["kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"]
        ),
        json!({
            "hypotheses": ["kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"],
            "kind": "finals",
            "ids": [],
            "finals": 1,
        })
    );
    // Every block of every control, chosen by its own set, and every control's ends in an entry's
    // shape: the strict block's end, then its [default_end] where it states one.
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(catalogue().join("native/controls"))
        .unwrap()
        .map(|dir| dir.unwrap().path())
        .filter(|dir| dir.join("end.toml").is_file())
        .collect();
    dirs.sort();
    assert!(!dirs.is_empty());
    let mut with_default_end = 0;
    for dir in dirs {
        let name = dir.display().to_string();
        let short = dir.file_name().unwrap().to_string_lossy().into_owned();
        let text = std::fs::read_to_string(dir.join("end.toml")).unwrap();
        let ends =
            expected_ends::control_ends(&name, &text).unwrap_or_else(|error| panic!("{error}"));
        for end in &ends.blocks {
            let readings = end.hypotheses.clone().unwrap_or_default();
            let json = expected_ends::read_control_dir(&dir, &readings)
                .unwrap_or_else(|error| panic!("{error}"));
            assert_eq!(json, expected_ends::control_end_json(end));
            println!("{short}: {json}");
        }
        let entry_shape =
            expected_ends::read_control_dir_ends(&dir).unwrap_or_else(|error| panic!("{error}"));
        let expected = ends.expected_ends();
        assert_eq!(
            entry_shape,
            expected_ends::to_json(Some(expected.as_slice())).unwrap()
        );
        assert_eq!(expected.len(), 1 + usize::from(ends.default_end.is_some()));
        assert_eq!(expected[0].assignment, None, "{short}");
        if let Some(default_end) = &ends.default_end {
            assert!(
                default_end
                    .assignment
                    .as_ref()
                    .is_some_and(|defaults| !defaults.is_empty()),
                "{short}"
            );
            with_default_end += 1;
            println!("{short} default_end: {entry_shape}");
        }
    }
    // Controls state a [default_end] since a8's ruling that controls have entries' shape.
    assert!(with_default_end > 0);
}
