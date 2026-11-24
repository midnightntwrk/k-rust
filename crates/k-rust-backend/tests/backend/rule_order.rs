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
            "owise{}()",
            Some(r#"priority{}("210")"#),
            "krust-priority-numbers",
        ),
        (r#"priority{}("300")"#, None, "krust-priority-numbers"),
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

/// An owise rule beside a rule of a number from 200 to 254 whose left-hand side matches no term
/// the owise rule's does needs no order between them: the text loads, and each runs.
#[test]
fn an_owise_rule_apart_from_a_late_number_runs() {
    let definition = BackendDefinition::internalize(
        &parse_definition(&text_from(
            "Lblb",
            "owise{}()",
            Some(r#"priority{}("210")"#),
        ))
        .unwrap(),
        "M",
    )
    .expect("the text loads");
    for (from, to) in [("Lbla", "Lblb"), ("Lblb", "Lblc")] {
        let subject = Pattern {
            term: internal_term(&definition, &format!("{from}{{}}()")),
            constraints: Vec::new(),
        };
        let expected = format!("{:?}", internal_term(&definition, &format!("{to}{{}}()")));
        let found = match rewrite_step(&definition, &subject, &mut FreshCounter::default())
            .expect("not stopped")
        {
            RewriteResult::Finished(applied) => format!("{:?}", applied.pattern.term),
            RewriteResult::Branch { branches, .. } if branches.len() == 1 => {
                format!("{:?}", branches[0].pattern.term)
            }
            other => panic!("unexpected step: {other:#?}"),
        };
        assert_eq!(found, expected, "{from}");
    }
}

/// A configuration with one `<k>` cell (`one`) and one with threads, each a `<k>` cell, in a set
/// (`top`), with an owise rule whose cell starts with `owise_head` and a rule of priority 210
/// whose cell starts with `late_head`.
fn cells(
    threads: bool,
    owise_head: &str,
    late_head: &str,
) -> Result<BackendDefinition, DefinitionError> {
    let rule = |head: &str, attributes: &str| {
        if threads {
            format!(
                r"  axiom{{}} \rewrites{{SortGeneratedTopCell{{}}}}(\and{{SortGeneratedTopCell{{}}}}(\top{{SortGeneratedTopCell{{}}}}(), top{{}}(threads{{}}(thread{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({head}{{}}(), dotk{{}}()))), Rest:SortThreads{{}}))), top{{}}(Rest:SortThreads{{}})) [{attributes}]
"
            )
        } else {
            format!(
                r"  axiom{{}} \rewrites{{SortGeneratedTopCell{{}}}}(\and{{SortGeneratedTopCell{{}}}}(\top{{SortGeneratedTopCell{{}}}}(), one{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({head}{{}}(), dotk{{}}())))), one{{}}(Lbl'-LT-'k'-GT-'{{}}(dotk{{}}()))) [{attributes}]
"
            )
        }
    };
    let text = String::from(
        r#"[]
module M
  sort SortK{} []
  sort SortKItem{} []
  sort SortKCell{} []
  sort SortGeneratedTopCell{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}()]
  symbol dotk{}() : SortK{} [constructor{}(), functional{}()]
  symbol Lbl'-LT-'k'-GT-'{}(SortK{}) : SortKCell{} [constructor{}(), functional{}()]
  symbol A{}() : SortKItem{} [constructor{}(), functional{}()]
  symbol B{}() : SortKItem{} [constructor{}(), functional{}()]
  hooked-sort SortThreads{}
    [hook{}("SET.Set"), unit{}(dotThreads{}()), element{}(thread{}()), concat{}(threads{}())]
  hooked-symbol dotThreads{}() : SortThreads{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol thread{}(SortKCell{}) : SortThreads{}
    [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol threads{}(SortThreads{}, SortThreads{}) : SortThreads{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  symbol top{}(SortThreads{}) : SortGeneratedTopCell{} [constructor{}(), functional{}()]
  symbol one{}(SortKCell{}) : SortGeneratedTopCell{} [constructor{}(), functional{}()]
"#,
    ) + &rule(owise_head, "owise{}()")
        + &rule(late_head, r#"priority{}("210")"#)
        + "endmodule []\n";
    BackendDefinition::internalize(&parse_definition(&text).unwrap(), "M")
}

/// Two rules whose one `<k>` cell, at one position, starts with distinct constructors match no
/// common term: the owise rule beside a late number loads. Threads in a set are matched cell by
/// cell, so a state holding both threads matches both rules whatever their heads, and the pair
/// is refused; as it is with one cell when the heads are the same.
#[test]
fn the_owise_guard_reads_the_k_cell_only_at_one_position() {
    cells(false, "A", "B").expect("one cell, distinct heads: the text loads");
    for (threads, late_head) in [(false, "A"), (true, "B"), (true, "A")] {
        let error = cells(threads, "A", late_head)
            .expect_err("refused")
            .to_string();
        assert!(
            error.starts_with("unsupported: ") && error.contains("krust-priority-numbers"),
            "threads {threads}, {late_head}: {error}"
        );
    }
}
