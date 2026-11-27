//! Plain symbols (no `constructor{}()`, no `function{}()`, no `functional{}()`): no attribute
//! states that their applications are free, so no algorithm reads one as a value of its own
//! sort distinct from the others.

use k_rust_backend::{
    definition::BackendDefinition,
    matching::{FailReason, MatchMode, MatchResult, match_terms_in_definition},
    term::HeadRole,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

const MODES: [MatchMode; 3] = [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies];

/// `Int < Exp`, both below `KItem`; the constant `one` of `Int`; the free constructor `lam` of
/// `Exp`; and three plain constants of `Exp`: `pick` with no attribute, `pickTotal` with
/// `total{}()` alone and `pickInjective` with `injective{}()` alone.
fn subsort_definition() -> BackendDefinition {
    let subsort = |sub: &str, sup: &str| {
        format!(
            r#"
            axiom{{R}} \exists{{R}}(Val:Sort{sup}{{}},
              \equals{{Sort{sup}{{}}, R}}(Val:Sort{sup}{{}},
                inj{{Sort{sub}{{}}, Sort{sup}{{}}}}(From:Sort{sub}{{}})))
              [subsort{{Sort{sub}{{}}, Sort{sup}{{}}}}()]"#
        )
    };
    let source = [
        r#"[]
        module MAIN
            sort SortKItem{} []
            sort SortInt{} []
            sort SortExp{} []
            symbol inj{From, To}(From) : To [sortInjection{}()]
            symbol one{}() : SortInt{} [constructor{}(), total{}()]
            symbol lam{}() : SortExp{} [constructor{}(), total{}()]
            symbol pick{}() : SortExp{} []
            symbol pickTotal{}() : SortExp{} [total{}()]
            symbol pickInjective{}() : SortExp{} [injective{}()]"#
            .to_owned(),
        subsort("Int", "Exp"),
        subsort("Int", "KItem"),
        subsort("Exp", "KItem"),
        "\nendmodule []".to_owned(),
    ]
    .concat();
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should load")
}

const PLAIN: [&str; 3] = ["pick", "pickTotal", "pickInjective"];

fn is_different_sorts(result: &MatchResult) -> bool {
    matches!(result, MatchResult::Failed(FailReason::DifferentSorts(..)))
}

/// Neither deferred nor undecided is a refutation: the pair is left open.
fn is_open(result: &MatchResult) -> bool {
    matches!(
        result,
        MatchResult::Indeterminate { .. } | MatchResult::Undecided(_)
    )
}

/// A plain application of `Exp` may denote the injection of an `Int`: no attribute of its head
/// states otherwise. So `inj{Int, KItem}(I)` against `inj{Exp, KItem}(pick())` is left open in
/// every mode, as is the mirrored pair and the bare variable `I:Int` against `pick()`. The
/// contrast is the free constructor `lam` of `Exp`, which builds a value of `Exp` distinct from
/// every injection into it: each pair is refuted by its sorts.
#[test]
fn a_plain_application_may_be_the_injection_of_a_subsort_value() {
    let definition = subsort_definition();
    for head in PLAIN {
        assert_eq!(
            definition.symbols()[head].attributes.head_role(),
            HeadRole::Plain,
            "{head}"
        );
    }
    let injected_variable = internal_term(&definition, "inj{SortInt{}, SortKItem{}}(I:SortInt{})");
    let injected_one = internal_term(&definition, "inj{SortInt{}, SortKItem{}}(one{}())");
    let bare_variable = internal_term(&definition, "I:SortInt{}");
    for mode in MODES {
        for head in PLAIN.into_iter().chain(["lam"]) {
            let free = head == "lam";
            let application = internal_term(&definition, &format!("{head}{{}}()"));
            let lifted = internal_term(
                &definition,
                &format!("inj{{SortExp{{}}, SortKItem{{}}}}({head}{{}}())"),
            );
            let pairs = [
                ("subsort pattern", &injected_variable, &lifted),
                ("subsort subject", &lifted, &injected_one),
                ("bare variable", &bare_variable, &application),
            ];
            for (arm, pattern, subject) in pairs {
                let result = match_terms_in_definition(mode, &definition, pattern, subject);
                if free {
                    assert!(
                        is_different_sorts(&result),
                        "{mode:?} {arm} {head}: {result:?}"
                    );
                } else {
                    assert!(is_open(&result), "{mode:?} {arm} {head}: {result:?}");
                }
            }
        }
    }
}
