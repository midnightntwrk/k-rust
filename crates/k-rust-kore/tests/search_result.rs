//! The solutions of a search result (`kore::search_result::solutions`): the configurations a
//! search binds its variable to, each with its predicate, and the refusal of every other form.

use k_rust_kore::kore::ast::Pattern;
use k_rust_kore::kore::parser::parse_pattern;
use k_rust_kore::kore::search_result::{ShapeError, solutions, solutions_node};

fn pattern(text: &str) -> Pattern {
    parse_pattern(text).unwrap()
}

const BOTTOM: &str = include_str!("fixtures/search-solutions/bottom.kore");
const ONE: &str = include_str!("fixtures/search-solutions/one.kore");
const THREE: &str = include_str!("fixtures/search-solutions/three.kore");
const PREDICATE: &str = include_str!("fixtures/search-solutions/predicate.kore");
const NON_EQUALS_LEAF: &str = include_str!("fixtures/search-solutions/non-equals-leaf.kore");
const VARIABLE_ON_THE_RIGHT: &str =
    include_str!("fixtures/search-solutions/variable-on-the-right.kore");

const S: &str = "SortGeneratedTopCell{}";

/// The configuration `<generatedTop><k> n </k></generatedTop>` for the literal `n`.
fn configuration(n: &str) -> String {
    format!(
        r#"Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{n}")), dotk{{}}())))"#
    )
}

fn binding(n: &str) -> String {
    format!(r"\equals{{{S}, {S}}}(VarResult:{S}, {})", configuration(n))
}

fn refusal(text: &str, variable: &str) -> ShapeError {
    let result = pattern(text);
    solutions(&result, variable).expect_err("the result is refused")
}

#[test]
fn bottom_has_no_solution() {
    let result = pattern(BOTTOM);
    assert_eq!(solutions(&result, "VarResult").unwrap(), []);
    // Contrast: one binding is one solution.
    assert_eq!(solutions(&pattern(ONE), "VarResult").unwrap().len(), 1);
}

#[test]
fn one_binding_is_one_solution_without_a_predicate() {
    let result = pattern(ONE);
    let found = solutions(&result, "VarResult").unwrap();
    assert_eq!(found.len(), 1);
    assert_eq!(*found[0].configuration, pattern(&configuration("1")));
    assert_eq!(found[0].predicate, None);
}

#[test]
fn a_nested_disjunction_of_three_gives_three_solutions_in_written_order() {
    let result = pattern(THREE);
    let found = solutions(&result, "VarResult").unwrap();
    let configurations = found
        .iter()
        .map(|solution| solution.configuration.clone())
        .collect::<Vec<_>>();
    assert_eq!(
        configurations,
        ["1", "2", "3"].map(|n| pattern(&configuration(n)))
    );
    assert!(found.iter().all(|solution| solution.predicate.is_none()));
}

/// A binding beside predicates, at any depth of an `\and` of the solution's sort: the predicates
/// conjoined in written order; one predicate alone is that predicate.
#[test]
fn a_solution_under_a_predicate_carries_it() {
    let result = pattern(PREDICATE);
    let found = solutions(&result, "VarResult").unwrap();
    assert_eq!(found.len(), 2);
    let configuration = pattern(
        r"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortInt{}, SortKItem{}}(VarX:SortInt{}), dotk{}())))",
    );
    assert_eq!(*found[0].configuration, configuration);
    assert_eq!(
        found[0].predicate.as_deref(),
        Some(&pattern(include_str!(
            "fixtures/search-solutions/predicate-1.kore"
        )))
    );
    assert_eq!(*found[1].configuration, configuration);
    assert_eq!(
        found[1].predicate.as_deref(),
        Some(&pattern(&format!(
            r#"\equals{{SortInt{{}}, {S}}}(VarX:SortInt{{}}, \dv{{SortInt{{}}}}("0"))"#
        )))
    );
}

/// The same result read for another variable: nothing binds it.
#[test]
fn a_wrong_variable_is_refused() {
    let error = refusal(ONE, "VarOther");
    assert_eq!(error.disjunct, Some(1));
    assert!(error.message.contains("binds no VarOther"), "{error}");
    assert!(solutions(&pattern(ONE), "VarResult").is_ok());
    // Under a conjunction as well.
    let error = refusal(PREDICATE, "VarOther");
    assert!(
        error.message.contains("no conjunct binds VarOther"),
        "{error}"
    );
}

/// A configuration where a disjunct should be: the second disjunct, named by its head.
#[test]
fn a_leaf_that_is_no_binding_is_refused_naming_it() {
    let error = refusal(NON_EQUALS_LEAF, "VarResult");
    assert_eq!(error.disjunct, Some(2));
    assert!(
        error
            .message
            .contains("an application of Lbl'-LT-'generatedTop'-GT-'"),
        "{error}"
    );
}

/// The binding of `ONE` written the other way round: refused, not read.
#[test]
fn the_variable_on_the_right_of_equals_is_refused() {
    let error = refusal(VARIABLE_ON_THE_RIGHT, "VarResult");
    assert_eq!(error.disjunct, Some(1));
    assert!(error.message.contains("right of \\equals"), "{error}");
}

#[test]
fn a_conjunct_that_is_no_predicate_is_refused_naming_its_constructor() {
    let text = format!(r"\and{{{S}}}({}, {})", binding("1"), configuration("2"));
    let error = refusal(&text, "VarResult");
    assert!(
        error.message.contains("conjunct 2 is no predicate")
            && error.message.contains("an application of"),
        "{error}"
    );
    // Under `\not` the application is still no predicate; under `\ceil` it is an operand.
    let text = format!(
        r"\and{{{S}}}({}, \not{{{S}}}({}))",
        binding("1"),
        configuration("2")
    );
    assert!(refusal(&text, "VarResult").message.contains("no predicate"));
    let text = format!(
        r"\and{{{S}}}({}, \ceil{{{S}, {S}}}({}))",
        binding("1"),
        configuration("2")
    );
    let result = pattern(&text);
    assert!(
        solutions(&result, "VarResult").unwrap()[0]
            .predicate
            .is_some()
    );
}

#[test]
fn two_bindings_in_one_solution_are_refused() {
    let text = format!(r"\and{{{S}}}({}, {})", binding("1"), binding("2"));
    assert!(
        refusal(&text, "VarResult")
            .message
            .contains("two conjuncts bind VarResult")
    );
}

#[test]
fn a_bottom_inside_the_disjunction_is_refused() {
    let text = format!(r"\or{{{S}}}({}, \bottom{{{S}}}())", binding("1"));
    let error = refusal(&text, "VarResult");
    assert_eq!(error.disjunct, Some(2));
    assert!(error.message.contains("\\bottom"), "{error}");
}

#[test]
fn a_quantified_solution_is_refused() {
    let text = format!(r"\exists{{{S}}}(VarZ:SortInt{{}}, {})", binding("1"));
    assert!(
        refusal(&text, "VarResult")
            .message
            .starts_with("\\exists is neither")
    );
}

#[test]
fn the_variable_free_in_the_configuration_or_a_predicate_is_refused() {
    let text = format!(
        r"\equals{{{S}, {S}}}(VarResult:{S}, Lbl'-LT-'generatedTop'-GT-'{{}}(VarResult:{S}))"
    );
    assert!(
        refusal(&text, "VarResult")
            .message
            .contains("configuration bound to VarResult holds VarResult free")
    );
    let text = format!(
        r"\and{{{S}}}({}, \ceil{{{S}, {S}}}(VarResult:{S}))",
        binding("1")
    );
    assert!(
        refusal(&text, "VarResult")
            .message
            .contains("conjunct 2 holds VarResult free")
    );
}

#[test]
fn the_solutions_have_a_json_form() {
    let result = pattern(PREDICATE);
    let found = solutions(&result, "VarResult").unwrap();
    let text = k_rust_kore::json_tree::to_string(&solutions_node(&found), false);
    let value: serde_json::Value = serde_json::from_str(&text).unwrap();
    let list = value.as_array().unwrap();
    assert_eq!(list.len(), 2);
    for (entry, solution) in list.iter().zip(&found) {
        let configuration =
            k_rust_kore::kore::json::from_str(&entry["configuration"].to_string()).unwrap();
        assert_eq!(&configuration, solution.configuration);
        let predicate = k_rust_kore::kore::json::from_str(&entry["predicate"].to_string()).unwrap();
        assert_eq!(Some(&predicate), solution.predicate.as_deref());
    }
    let one = pattern(ONE);
    let found = solutions(&one, "VarResult").unwrap();
    let value: serde_json::Value = serde_json::from_str(&k_rust_kore::json_tree::to_string(
        &solutions_node(&found),
        false,
    ))
    .unwrap();
    assert_eq!(value[0]["predicate"], serde_json::Value::Null);
}

/// `\top` at the conjunction's sort is its unit: a binding beside it alone carries no predicate,
/// where a binding beside `\ceil` carries that.
#[test]
fn top_beside_a_binding_is_no_predicate() {
    let text = format!(r"\and{{{S}}}({}, \top{{{S}}}())", binding("1"));
    let result = pattern(&text);
    let found = solutions(&result, "VarResult").unwrap();
    assert_eq!(*found[0].configuration, pattern(&configuration("1")));
    assert_eq!(found[0].predicate, None);
    let text = format!(
        r"\and{{{S}}}({}, \ceil{{SortInt{{}}, {S}}}(VarX:SortInt{{}}))",
        binding("1")
    );
    let result = pattern(&text);
    assert!(
        solutions(&result, "VarResult").unwrap()[0]
            .predicate
            .is_some()
    );
}
