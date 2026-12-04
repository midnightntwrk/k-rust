//! A hook's description states its value only at arguments of the sorts its hook names
//! (kk:t405-hook-attribute [ruling.kore] (2)), and a sort is the integers or the strings by its
//! hook only, never by its name. At an argument of a `SortInt` or `SortString` declared with
//! domain values and no hook, `INT.tdiv`, `INT.add` and `IO.logString` therefore state nothing:
//! the application is not evaluated, and where a run would use it the refusal names that cause,
//! the argument's sort carrying no hook the hook reads it by (`ArgumentSortUnhooked`), not an
//! evaluator that failed to reduce its arguments. The same applications at hooked sorts compute.

use k_rust::backend::{
    Backend, BackendDiagnosticOutput, BackendOptions, ExecuteRequest, KoreExecutionLeaf,
    KoreExecutionResult, SearchFailureOutput,
};
use k_rust::kore::parser::parse_pattern;

/// The definition, with `SortInt` and `SortString` declared by `sorts`.
fn definition(sorts: &str) -> String {
    format!(
        r#"[]
    module MAIN
        {sorts}
        sort SortK{{}} []
        sort SortState{{}} []
        symbol startPartial{{}}() : SortState{{}} [constructor{{}}()]
        symbol startTotal{{}}() : SortState{{}} [constructor{{}}()]
        symbol startLog{{}}() : SortState{{}} [constructor{{}}()]
        symbol out{{}}(SortInt{{}}) : SortState{{}} [constructor{{}}()]
        symbol logged{{}}(SortK{{}}) : SortState{{}} [constructor{{}}()]
        symbol dotk{{}}() : SortK{{}} [constructor{{}}()]
        hooked-symbol tdiv{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
            [function{{}}(), hook{{}}("INT.tdiv")]
        hooked-symbol add{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
            [function{{}}(), total{{}}(), hook{{}}("INT.add")]
        hooked-symbol log{{}}(SortString{{}}) : SortK{{}}
            [function{{}}(), hook{{}}("IO.logString")]
        axiom{{}} \rewrites{{SortState{{}}}}(
            \and{{SortState{{}}}}(startPartial{{}}(), \top{{SortState{{}}}}()),
            out{{}}(tdiv{{}}(\dv{{SortInt{{}}}}("7"), \dv{{SortInt{{}}}}("2")))
        ) [label{{}}("partial")]
        axiom{{}} \rewrites{{SortState{{}}}}(
            \and{{SortState{{}}}}(startTotal{{}}(), \top{{SortState{{}}}}()),
            out{{}}(add{{}}(\dv{{SortInt{{}}}}("2"), \dv{{SortInt{{}}}}("3")))
        ) [label{{}}("total")]
        axiom{{}} \rewrites{{SortState{{}}}}(
            \and{{SortState{{}}}}(startLog{{}}(), \top{{SortState{{}}}}()),
            logged{{}}(log{{}}(\dv{{SortString{{}}}}("line")))
        ) [label{{}}("log")]
    endmodule []"#
    )
}

const HOOKED: &str = r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]"#;

const UNHOOKED: &str = r#"sort SortInt{} [hasDomainValues{}()]
        sort SortString{} [hasDomainValues{}()]"#;

fn run(sorts: &str, start: &str) -> KoreExecutionResult {
    let mut backend = Backend::new(&definition(sorts), "MAIN", BackendOptions::DEFAULT)
        .unwrap_or_else(|error| panic!("the definition loads: {error:?}"));
    let state = parse_pattern(start).expect("a KORE pattern");
    backend
        .execute_kore(ExecuteRequest::new(state))
        .unwrap_or_else(|error| panic!("{start} runs: {error:?}"))
}

fn only_leaf(result: &KoreExecutionResult) -> &KoreExecutionLeaf {
    assert_eq!(result.leaves.len(), 1, "{result:#?}");
    &result.leaves[0]
}

/// The leaf's unsupported-hook refusal, as `(hook, reason)`.
fn refusal(leaf: &KoreExecutionLeaf) -> (&str, &str) {
    match &leaf.cause {
        Some(SearchFailureOutput::UnsupportedHook { hook, reason, .. }) => (hook, reason),
        other => panic!("not an unsupported-hook refusal: {other:#?}\n{leaf:#?}"),
    }
}

/// The reason text of the unhooked `sort`: the argument is not of the hook's domain.
fn unhooked(sort: &str) -> String {
    format!(
        "an argument is of the sort {sort}, which carries no hook the hook reads it by, so the \
         argument is not of the hook's domain and its description states no value there"
    )
}

/// The reasons of the leaf's `unsupported-hook-unevaluated` warnings for `hook`.
fn warnings<'a>(leaf: &'a KoreExecutionLeaf, hook: &str) -> Vec<&'a str> {
    leaf.diagnostics
        .iter()
        .filter_map(|diagnostic| match diagnostic {
            BackendDiagnosticOutput::UnsupportedHookUnevaluated {
                hook: named,
                reason,
                ..
            }
                if named == hook =>
            {
                Some(reason.as_str())
            }
            _ => None,
        })
        .collect()
}

fn printed(leaf: &KoreExecutionLeaf) -> String {
    leaf.state.to_string()
}

/// `tdiv(7, 2)` of the partial `INT.tdiv`: at an unhooked `SortInt` its definedness is unknown,
/// so the step to a state holding it is refused with the unhooked sort as its cause; at the
/// hooked sort it is 3.
#[test]
fn a_partial_hook_at_an_unhooked_sort_is_refused_for_that_sort() {
    let refused = run(UNHOOKED, "startPartial{}()");
    let leaf = only_leaf(&refused);
    assert_eq!(
        refusal(leaf),
        ("INT.tdiv", unhooked("SortInt{}").as_str()),
        "{leaf:#?}"
    );
    let computed = run(HOOKED, "startPartial{}()");
    let leaf = only_leaf(&computed);
    assert!(leaf.cause.is_none(), "{leaf:#?}");
    assert!(
        printed(leaf).contains(r#"\dv{SortInt{}}("3")"#),
        "{}",
        printed(leaf)
    );
}

/// `add(2, 3)` of the total `INT.add`: at an unhooked `SortInt` it is left unevaluated with a
/// warning naming the unhooked sort, and the final state holding it is refused for that cause;
/// at the hooked sort it is 5.
#[test]
fn a_total_hook_at_an_unhooked_sort_is_deferred_and_refused_for_that_sort() {
    let refused = run(UNHOOKED, "startTotal{}()");
    let leaf = only_leaf(&refused);
    let reason = unhooked("SortInt{}");
    assert_eq!(
        refusal(leaf),
        ("INT.add", reason.as_str()),
        "{leaf:#?}"
    );
    assert!(
        warnings(leaf, "INT.add")
            .iter()
            .all(|warned| *warned == reason),
        "{leaf:#?}"
    );
    let computed = run(HOOKED, "startTotal{}()");
    let leaf = only_leaf(&computed);
    assert!(leaf.cause.is_none(), "{leaf:#?}");
    assert!(warnings(leaf, "INT.add").is_empty(), "{leaf:#?}");
    assert!(
        printed(leaf).contains(r#"\dv{SortInt{}}("5")"#),
        "{}",
        printed(leaf)
    );
}

/// `IO.logString` of a text of an unhooked `SortString`: an effect is the refusal at once, with
/// the unhooked sort as its cause, and nothing is logged; at the hooked sort the line is logged.
#[test]
fn io_log_string_at_an_unhooked_sort_is_refused_for_that_sort() {
    let refused = run(UNHOOKED, "startLog{}()");
    let leaf = only_leaf(&refused);
    assert_eq!(
        refusal(leaf),
        ("IO.logString", unhooked("SortString{}").as_str()),
        "{leaf:#?}"
    );
    assert!(refused.effects.is_empty(), "{:#?}", refused.effects);
    let logged = run(HOOKED, "startLog{}()");
    let leaf = only_leaf(&logged);
    assert!(leaf.cause.is_none(), "{leaf:#?}");
    assert!(!logged.effects.is_empty(), "{logged:#?}");
}
