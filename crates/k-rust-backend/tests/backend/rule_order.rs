//! Rewrite axioms whose marks state several numbers (kk:t410-two-priority-attributes,
//! kk:t424-rewrite-owise-beside-another-priority): a step from a sort where the order of the
//! rewrite axioms differs between the numbers answers the entry's open point, and elsewhere the
//! rules run in the one order every number gives (`rule_order`).

use k_rust_backend::definition::{BackendDefinition, DefinitionError};
use k_rust_backend::fresh::FreshCounter;
use k_rust_backend::open_point::OpenPoint;
use k_rust_backend::rewrite::{IndeterminateReason, Pattern, RewriteResult, rewrite_step};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

/// The texts of t410 and t424 with constructor constants: a => b with `first`, and a => c with
/// `second` where it is given.
fn text(first: &str, second: Option<&str>) -> String {
    text_from("Lbla", first, second)
}

/// [`text`] with the second rule rewriting `source` to c.
fn text_from(source: &str, first: &str, second: Option<&str>) -> String {
    let rule = |from: &str, target: &str, attributes: &str| {
        format!(
            "  axiom{{}} \\rewrites{{SortS{{}}}}(\\and{{SortS{{}}}}(\\top{{SortS{{}}}}(), {from}{{}}()), \\and{{SortS{{}}}}(\\top{{SortS{{}}}}(), {target}{{}}())) [{attributes}]\n"
        )
    };
    let mut text = String::from("[]\nmodule M\n  sort SortS{} []\n");
    for constant in ["Lbla", "Lblb", "Lblc"] {
        text.push_str(&format!(
            "  symbol {constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
        ));
    }
    text.push_str(&rule("Lbla", "Lblb", first));
    if let Some(second) = second {
        text.push_str(&rule(source, "Lblc", second));
    }
    text.push_str("endmodule []\n");
    text
}

fn load(first: &str, second: Option<&str>) -> Result<BackendDefinition, DefinitionError> {
    BackendDefinition::internalize(&parse_definition(&text(first, second)).unwrap(), "M")
}

/// The step from a: the point it answers, or the one successor it steps to.
fn step(first: &str, second: Option<&str>) -> Result<OpenPoint, String> {
    let definition = load(first, second).expect("the text loads");
    let subject = Pattern {
        term: internal_term(&definition, "Lbla{}()"),
        constraints: Vec::new(),
    };
    match rewrite_step(&definition, &subject, &mut FreshCounter::default()).expect("not stopped") {
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::OpenPoint { point, .. },
            ..
        } => Ok(point),
        RewriteResult::Finished(applied) => Err(format!("{:?}", applied.pattern.term)),
        RewriteResult::Branch { branches, .. } if branches.len() == 1 => {
            Err(format!("{:?}", branches[0].pattern.term))
        }
        other => panic!("unexpected step: {other:#?}"),
    }
}

fn steps_to(first: &str, second: Option<&str>, constant: &str) {
    let definition = load(first, second).expect("the text loads");
    let expected = format!(
        "{:?}",
        internal_term(&definition, &format!("{constant}{{}}()"))
    );
    assert_eq!(step(first, second), Err(expected), "{first} / {second:?}");
}

const FORTY_SIXTY: &str = r#"priority{}("40"), priority{}("60")"#;
const SIXTY_FORTY: &str = r#"priority{}("60"), priority{}("40")"#;
const OWISE_FORTY: &str = r#"owise{}(), priority{}("40")"#;

/// t410's text, in either order of its attributes, is open; t422's control, which states one
/// number twice, steps a to b.
#[test]
fn two_numbers_beside_a_number_between_them_are_t410s_open_point() {
    assert_eq!(step(FORTY_SIXTY, Some("")), Ok(OpenPoint::T410));
    assert_eq!(step(SIXTY_FORTY, Some("")), Ok(OpenPoint::T410));
    assert_eq!(
        step(FORTY_SIXTY, Some(r#"priority{}("60")"#)),
        Ok(OpenPoint::T410)
    );
    steps_to(r#"priority{}("40"), priority{}("040")"#, Some(""), "Lblb");
}

/// Where every number gives one order the step runs: the form alone at its sort, or beside a
/// number outside its interval.
#[test]
fn two_numbers_that_give_one_order_run() {
    steps_to(FORTY_SIXTY, None, "Lblb");
    steps_to(FORTY_SIXTY, Some(r#"priority{}("70")"#), "Lblb");
    steps_to(FORTY_SIXTY, Some(r#"priority{}("30")"#), "Lblc");
}

/// t424's text is open; alone, or beside a number below both of its own, it runs.
#[test]
fn owise_beside_a_number_is_t424s_open_point_where_the_order_differs() {
    assert_eq!(step(OWISE_FORTY, Some("")), Ok(OpenPoint::T424));
    steps_to(OWISE_FORTY, None, "Lblb");
    steps_to(OWISE_FORTY, Some(r#"priority{}("30")"#), "Lblc");
    steps_to(
        r#"owise{}(), priority{}("200")"#,
        Some(r#"priority{}("40")"#),
        "Lblc",
    );
}

/// Valid KORE the backend does not run is refused as unsupported, naming its ticket.
#[test]
fn unranked_numbers_are_unsupported() {
    for (first, second, ticket) in [
        (
            r#"priority{}("9007199254740992")"#,
            None,
            "krust-priority-numbers",
        ),
        (
            "owise{}()",
            Some(r#"priority{}("18446744073709551616")"#),
            "krust-priority-numbers",
        ),
        (
            FORTY_SIXTY,
            Some(r#"priority{}("50"), priority{}("70")"#),
            "rewrite-several-numbers-overlap",
        ),
    ] {
        let error = load(first, second).expect_err("refused").to_string();
        assert!(
            error.starts_with("unsupported: ")
                && error.contains(ticket)
                && !error.contains("Invalid"),
            "{first} / {second:?}: {error}"
        );
    }
}

/// The successors of the step from a, each as the internal term prints, sorted.
fn successors(first: &str, second: Option<&str>) -> Vec<String> {
    let definition = load(first, second).expect("the text loads");
    let subject = Pattern {
        term: internal_term(&definition, "Lbla{}()"),
        constraints: Vec::new(),
    };
    let mut found = match rewrite_step(&definition, &subject, &mut FreshCounter::default())
        .expect("not stopped")
    {
        RewriteResult::Finished(applied) => vec![format!("{:?}", applied.pattern.term)],
        RewriteResult::Branch { branches, .. } => branches
            .iter()
            .map(|branch| format!("{:?}", branch.pattern.term))
            .collect(),
        other => panic!("unexpected step: {other:#?}"),
    };
    found.sort();
    found
}

/// owise ranks 200, as K's text gives it (kk:t02-step-successors (1)): before a rule of 210, so
/// a steps to b; after a rule of 190, so a steps to c; beside a rule of 200 a tie, so a steps to
/// both. A priority past a byte, alone, loads and runs.
#[test]
fn owise_ranks_200_among_the_rewrite_rules() {
    steps_to("owise{}()", Some(r#"priority{}("210")"#), "Lblb");
    steps_to("owise{}()", Some(r#"priority{}("190")"#), "Lblc");
    let definition = load("owise{}()", Some(r#"priority{}("200")"#)).expect("the text loads");
    let mut both = ["Lblb", "Lblc"]
        .map(|constant| {
            format!(
                "{:?}",
                internal_term(&definition, &format!("{constant}{{}}()"))
            )
        })
        .to_vec();
    both.sort();
    assert_eq!(successors("owise{}()", Some(r#"priority{}("200")"#)), both);
    steps_to(r#"priority{}("300")"#, None, "Lblb");
    steps_to(
        r#"priority{}("9007199254740991")"#,
        Some(r#"priority{}("300")"#),
        "Lblc",
    );
}

/// A function `f` with an owise equation f(X) = c and an equation f(a) = b with `attributes`.
fn equations(attributes: &str) -> Result<BackendDefinition, DefinitionError> {
    let equation = |argument: &str, result: &str, attributes: &str| {
        format!(
            "  axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\and{{R}}(\\in{{SortS{{}}, R}}(X0:SortS{{}}, {argument}), \\top{{R}}())), \\equals{{SortS{{}}, R}}(Lblf{{}}(X0:SortS{{}}), \\and{{SortS{{}}}}({result}{{}}(), \\top{{SortS{{}}}}()))) [{attributes}]\n"
        )
    };
    let mut text = String::from("[]\nmodule M\n  sort SortS{} []\n");
    for constant in ["Lbla", "Lblb", "Lblc"] {
        text.push_str(&format!(
            "  symbol {constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
        ));
    }
    text.push_str("  symbol Lblf{}(SortS{}) : SortS{} [function{}()]\n");
    text.push_str(&equation(
        "VarO:SortS{}",
        "Lblc",
        r#"label{}("f-owise"), owise{}()"#,
    ));
    text.push_str(&equation("Lbla{}()", "Lblb", attributes));
    text.push_str("endmodule []\n");
    BackendDefinition::internalize(&parse_definition(&text).unwrap(), "M")
}

/// An owise function equation ranks 200 beside its function's other equations, as K's text gives
/// it: the function loads whatever its sibling's number, below, at or above 200, or none.
#[test]
fn an_owise_equation_beside_any_sibling_loads() {
    for number in ["199", "200", "210", "300"] {
        equations(&format!(
            r#"label{{}}("f-sibling"), priority{{}}("{number}")"#
        ))
        .unwrap_or_else(|error| panic!("{number}: {error}"));
    }
    equations(r#"label{}("f-plain")"#).expect("a sibling of no stated number loads");
}
