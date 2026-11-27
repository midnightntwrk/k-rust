//! One pattern read against the signature a module of a definition sees
//! (`kore::validity::read_pattern`): its sort, and its first violation of kore-syntax.md's
//! pattern conditions.

use k_rust_kore::kore::ast::{Definition, Pattern, Sort};
use k_rust_kore::kore::json as kore_json;
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
use k_rust_kore::kore::validity::{
    Condition, PatternReading, ReadPatternError, Site, first_violation, pattern_reading_node,
    read_pattern, read_sort_json,
};

/// A top cell over a `<k>` cell, in `PATTERN-READING`; `PATTERN-READING-MAIN` imports it and
/// `UNRELATED` does not.
fn definition() -> Definition {
    parse_definition(include_str!("fixtures/pattern-reading/definition.kore")).unwrap()
}

fn pattern(text: &str) -> Pattern {
    parse_pattern(text).unwrap()
}

fn sort(name: &str) -> Sort {
    Sort::Application {
        name: name.to_owned(),
        arguments: Vec::new(),
    }
}

fn read(module: &str, text: &str) -> PatternReading {
    read_pattern(&definition(), module, &pattern(text)).unwrap()
}

const TOP: &str = include_str!("fixtures/pattern-reading/top.kore");
const UNKNOWN_SYMBOL: &str = include_str!("fixtures/pattern-reading/unknown-symbol.kore");
const SORT_MISMATCH: &str = include_str!("fixtures/pattern-reading/sort-mismatch.kore");
const K_CELL: &str = include_str!("fixtures/pattern-reading/k-cell.kore");

#[test]
fn the_fixture_definition_is_valid() {
    assert_eq!(first_violation(&definition()), None);
}

/// A well-sorted top cell reads at its sort, in the module that declares its symbols and in one
/// that imports it.
#[test]
fn a_well_sorted_top_cell_reads_at_the_top_cell_sort() {
    for module in ["PATTERN-READING", "PATTERN-READING-MAIN"] {
        let reading = read(module, TOP);
        assert_eq!(reading.violation, None, "{module}");
        assert_eq!(reading.sort, Some(sort("SortGeneratedTopCell")), "{module}");
    }
}

/// A pattern that reads is reported at its own sort, which need not be the top cell's: the
/// caller requires that sort.
#[test]
fn a_well_sorted_pattern_of_another_sort_reads_at_that_sort() {
    let reading = read("PATTERN-READING", K_CELL);
    assert_eq!(reading.violation, None);
    assert_eq!(reading.sort, Some(sort("SortKCell")));
}

/// The top cell with `dotk` spelled `dotj`: the one difference is the undeclared head, named.
/// The root's sort is still known, so a caller requires the violation to be absent as well.
#[test]
fn an_unknown_symbol_is_an_undeclared_head_naming_it() {
    let reading = read("PATTERN-READING", UNKNOWN_SYMBOL);
    let violation = reading.violation.expect("an unknown symbol does not read");
    assert_eq!(violation.condition, Condition::UndeclaredHead);
    assert_eq!(violation.condition.entry(), "kk:t417-undeclared-use");
    assert!(violation.message.contains("dotj"), "{violation:?}");
    assert_eq!(violation.module, "PATTERN-READING");
    assert_eq!(violation.sentence, None);
    assert_eq!(reading.sort, Some(sort("SortGeneratedTopCell")));
}

/// The top cell applied to the `<k>` cell's content instead of the cell: an argument of sort
/// `SortK` where `SortKCell` is declared.
#[test]
fn a_sort_mismatch_is_an_argument_of_another_sort() {
    let reading = read("PATTERN-READING", SORT_MISMATCH);
    let violation = reading.violation.expect("a sort mismatch does not read");
    assert_eq!(violation.condition, Condition::ArgumentSort);
    assert_eq!(
        violation.condition.entry(),
        "kk:t412-ill-sorted-application"
    );
    assert!(
        violation.message.contains("SortK{}") && violation.message.contains("SortKCell{}"),
        "{violation:?}"
    );
}

/// The same top cell, read in a module that does not import the declarations: its head is
/// undeclared in that scope.
#[test]
fn a_pattern_reads_only_in_a_scope_that_declares_its_heads() {
    let reading = read("UNRELATED", TOP);
    let violation = reading
        .violation
        .expect("UNRELATED declares none of the heads");
    assert_eq!(violation.condition, Condition::UndeclaredHead);
    assert!(violation.message.contains("generatedTop"), "{violation:?}");
    assert_eq!(violation.module, "UNRELATED");
    assert_eq!(reading.sort, None, "the root's head is undeclared");
}

/// A module the definition does not declare is refused, naming it; the same pattern in a module
/// it declares reads.
#[test]
fn an_unknown_module_is_refused_naming_it() {
    let error = read_pattern(&definition(), "PATTERN-READING-MISSING", &pattern(TOP)).unwrap_err();
    assert_eq!(
        error,
        ReadPatternError::UnknownModule("PATTERN-READING-MISSING".to_owned())
    );
    assert!(error.to_string().contains("PATTERN-READING-MISSING"));
    assert!(read_pattern(&definition(), "PATTERN-READING", &pattern(TOP)).is_ok());
}

/// A module name declared twice determines no scope, and is refused.
#[test]
fn a_module_declared_twice_is_refused_as_ambiguous() {
    let text = "[] module M sort SortA{} [] endmodule [] module M endmodule []";
    let definition = parse_definition(text).unwrap();
    let error = read_pattern(&definition, "M", &pattern(r"\top{SortA{}}()")).unwrap_err();
    assert_eq!(error, ReadPatternError::AmbiguousModule("M".to_owned()));
}

/// A sort variable is in no pattern's scope here: the pattern is read as an `axiom{}`'s.
#[test]
fn a_sort_variable_is_unlisted() {
    let reading = read("PATTERN-READING", r"\top{S}()");
    let violation = reading.violation.expect("no sort variable is in scope");
    assert_eq!(violation.condition, Condition::UnlistedSortVariable);
    assert_eq!(reading.sort, None);
}

/// The JSON form: the sort as KORE JSON v1 writes a sort, and the violation without `sentence`.
#[test]
fn the_reading_has_a_json_form() {
    let node = |text| {
        let reading = read("PATTERN-READING", text);
        serde_json::from_str::<serde_json::Value>(&k_rust_kore::json_tree::to_string(
            &pattern_reading_node(&reading, None),
            false,
        ))
        .unwrap()
    };
    let top = node(TOP);
    assert_eq!(
        top,
        serde_json::json!({
            "sort": {"tag": "SortApp", "name": "SortGeneratedTopCell", "args": []},
            "violation": null,
            "sortMatches": null,
        })
    );
    let unknown = node(UNKNOWN_SYMBOL);
    assert_eq!(unknown["violation"]["condition"], "UndeclaredHead");
    assert_eq!(unknown["violation"]["entry"], "kk:t417-undeclared-use");
    assert_eq!(unknown["violation"]["module"], "PATTERN-READING");
    assert!(unknown["violation"].get("sentence").is_none());
    assert_eq!(unknown["sort"]["name"], "SortGeneratedTopCell");
}

/// The top cell against the top cell's sort matches; the same pattern against another sort does
/// not, and with no sort expected the answer is `null`. A mismatch is no violation.
#[test]
fn an_expected_sort_is_compared_structurally() {
    let reading = read("PATTERN-READING", TOP);
    let top = read_sort_json(r#"{"tag": "SortApp", "name": "SortGeneratedTopCell", "args": []}"#)
        .unwrap();
    let k_cell = read_sort_json(r#"{"tag": "SortApp", "name": "SortKCell", "args": []}"#).unwrap();
    assert_eq!(top, sort("SortGeneratedTopCell"));
    assert!(reading.sort_matches(&top));
    assert!(!reading.sort_matches(&k_cell));
    let field = |expected: Option<&Sort>| {
        let node = pattern_reading_node(&reading, expected);
        let value: serde_json::Value =
            serde_json::from_str(&k_rust_kore::json_tree::to_string(&node, false)).unwrap();
        assert_eq!(value["violation"], serde_json::Value::Null);
        value["sortMatches"].clone()
    };
    assert_eq!(field(Some(&top)), serde_json::json!(true));
    assert_eq!(field(Some(&k_cell)), serde_json::json!(false));
    assert_eq!(field(None), serde_json::Value::Null);
}

/// A sort that cannot be known matches no expected sort.
#[test]
fn an_unknown_sort_matches_nothing() {
    let reading = read("UNRELATED", TOP);
    assert_eq!(reading.sort, None);
    assert!(!reading.sort_matches(&sort("SortGeneratedTopCell")));
    // Contrast: the same pattern in a scope that declares it.
    assert!(read("PATTERN-READING", TOP).sort_matches(&sort("SortGeneratedTopCell")));
}

#[test]
fn an_expected_sort_that_is_no_sort_json_is_refused() {
    assert!(read_sort_json(r#"{"tag": "App", "name": "SortKCell", "args": []}"#).is_err());
    assert!(read_sort_json(r#"{"tag": "SortApp", "name": "SortKCell", "args": []}"#).is_ok());
}

const K_CELL_RAW_CHARACTER: &str =
    include_str!("fixtures/pattern-reading/k-cell-raw-character.kore");
const K_CELL_ESCAPED_CHARACTER: &str =
    include_str!("fixtures/pattern-reading/k-cell-escaped-character.kore");

/// A pattern read from KORE text whose literal writes U+00E9 as itself is no KORE text, whatever
/// its sorts: the reading reports the string literal grammar's condition (entry
/// kk:t492-raw-non-ascii-literal, cited to
/// kore-syntax.md:17-29) at the literal, the fourth node in pre-order (`<k>`, `kseq`, `inj`, the
/// domain value), though the pattern is well sorted. The contrast is the same code point written
/// as an escape, and the raw reading given as KORE JSON, which spells no literal: both read at
/// `SortKCell`.
#[test]
fn a_raw_character_in_a_text_pattern_is_reported_at_its_literal() {
    let reading = read("PATTERN-READING", K_CELL_RAW_CHARACTER);
    let violation = reading.violation.expect("a raw U+00E9 is no KORE text");
    assert_eq!(violation.condition, Condition::RawCharacterInLiteral);
    assert_eq!(violation.condition.entry(), "kk:t492-raw-non-ascii-literal");
    // A pattern read alone is valid only if it conforms to the grammar of <pattern>, so the
    // violation is cited to that statement beside the string literal grammar's.
    assert_eq!(violation.site, Site::Pattern);
    assert_eq!(
        violation.citation(),
        "kore-syntax.md:17-29, String literals; \
         kore-syntax.md:323, a valid pattern conforms to the grammar of <pattern>"
    );
    assert_eq!(
        (
            violation.module.as_str(),
            violation.sentence,
            violation.node
        ),
        ("PATTERN-READING", None, 4)
    );
    assert!(violation.message.contains("U+00E9"), "{violation:?}");
    assert_eq!(reading.sort, Some(sort("SortKCell")));

    let escaped = read("PATTERN-READING", K_CELL_ESCAPED_CHARACTER);
    assert_eq!(escaped.violation, None);
    assert_eq!(escaped.sort, Some(sort("SortKCell")));

    let json = kore_json::to_string(&pattern(K_CELL_RAW_CHARACTER)).unwrap();
    let from_json = read_pattern(
        &definition(),
        "PATTERN-READING",
        &kore_json::from_str(&json).unwrap(),
    )
    .unwrap();
    assert_eq!(from_json, escaped);
}
