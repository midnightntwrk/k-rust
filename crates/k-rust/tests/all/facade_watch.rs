//! Lane FACADEWATCH (k-rust-a8's ruling (A) of 2026-12-05): the Backend facade's execute and
//! search requests watch every state the run visits against the text the session holds, as the
//! kore-rpc server's `execute` does, and refuse where a state meets a coverage or an overload
//! axiom of the text; a session that holds no text answers unchecked, and its JSON responses say
//! so (`"checked": false`).

use k_rust::{
    backend::{
        Backend, BackendOptions, ExecuteRequest, ReadingModeArg, SearchPatternRequest,
        SearchRequest,
    },
    direct_answer::tickets,
    kore::parser::{parse_definition, parse_pattern},
};

/// whole_text's `MET_COVERAGE_INJ_TEXT` with one more rule, out(X) => fin(), as the kore-rpc
/// server's pin `execute_refuses_a_coverage_the_run_meets_at_an_intermediate_state` reads it:
/// the run from go() visits out(f(inj(h(b())))), which holds h's application at a position the
/// rules' patterns cover by generator forms, and ends at fin(), which holds none, so only a watch
/// over the visited states finds the coverage.
const MET_COVERAGE_MID_TEXT: &str = r#"[]
module NJCOV3-MID
  sort SortD{} []
  sort SortT{} []
  sort SortE{} []
  sort SortP{} []
  sort SortQ{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lblz{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbls{}(SortD{}) : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbla{}() : SortE{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortE{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblh{}(SortE{}) : SortD{} [function{}()]
  symbol Lblf{}(SortT{}) : SortP{} [function{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblf{}(K0:SortT{}))) []
  symbol Lbldone{}() : SortP{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblgo{}() : SortQ{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblout{}(SortP{}) : SortQ{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, inj{SortD{}, SortT{}} (From:SortD{}))) [subsort{SortD{}, SortT{}}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblh{}(K0:SortE{}))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortE{}, R} (X0:SortE{}, Lbla{}()), \top{R} ())), \equals{SortD{}, R} (Lblh{}(X0:SortE{}), \and{SortD{}} (Lblz{}(), \top{SortD{}} ()))) []
  axiom{} \or{SortD{}} (Lblz{}(), \exists{SortD{}} (X:SortD{}, Lbls{}(X:SortD{})), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortT{}, R} (X0:SortT{}, inj{SortD{}, SortT{}} (Lblz{}())), \top{R} ())), \equals{SortP{}, R} (Lblf{}(X0:SortT{}), \and{SortP{}} (Lbldone{}(), \top{SortP{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortT{}, R} (X0:SortT{}, inj{SortD{}, SortT{}} (Lbls{}(X:SortD{}))), \top{R} ())), \equals{SortP{}, R} (Lblf{}(X0:SortT{}), \and{SortP{}} (Lbldone{}(), \top{SortP{}} ()))) []
  axiom{} \rewrites{SortQ{}} (Lblgo{}(), Lblout{}(Lblf{}(inj{SortD{}, SortT{}} (Lblh{}(Lblb{}()))))) []
  symbol Lblfin{}() : SortQ{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortQ{}} (Lblout{}(X:SortP{}), Lblfin{}()) []
endmodule []
"#;

/// The refusal at the coverage the run from go() meets at out(f(inj(h(b())))).
fn is_coverage_refusal(message: &str) -> bool {
    message.starts_with("undecided text: ")
        && message.contains(tickets::NOJUNK_COVERAGE)
        && message.contains("Lblh, whose application the run reached unevaluated")
}

fn go() -> k_rust::kore::ast::Pattern {
    parse_pattern("Lblgo{}()").unwrap()
}

/// Over a session holding the text, every execute and search form refuses with the coverage, in
/// default mode, where before each reported fin() (or, the pattern search, its match) as an
/// answer: the watch ended the path at the visited state, so no result is the run's answer.
#[test]
fn a_session_holding_the_text_refuses_a_coverage_its_run_meets_midway() {
    let backend = || {
        Backend::new(
            MET_COVERAGE_MID_TEXT,
            "NJCOV3-MID".to_owned(),
            BackendOptions::DEFAULT,
        )
        .unwrap()
    };
    let refusals = [
        (
            "execute",
            backend()
                .execute_kore(ExecuteRequest::new(go()))
                .map(drop)
                .unwrap_err(),
        ),
        (
            "execute json",
            backend()
                .execute_json(ExecuteRequest::new(go()))
                .map(drop)
                .unwrap_err(),
        ),
        (
            "search",
            backend()
                .search_kore(SearchRequest::new(go()))
                .map(drop)
                .unwrap_err(),
        ),
        (
            "search paths",
            backend()
                .search_paths_kore(SearchRequest::new(go()))
                .map(drop)
                .unwrap_err(),
        ),
        (
            "search pattern",
            backend()
                .search_pattern_kore(SearchPatternRequest::new(
                    go(),
                    parse_pattern("Lblfin{}()").unwrap(),
                ))
                .map(drop)
                .unwrap_err(),
        ),
        (
            "search pattern paths",
            backend()
                .search_pattern_paths_kore(SearchPatternRequest::new(
                    go(),
                    parse_pattern("Lblfin{}()").unwrap(),
                ))
                .map(drop)
                .unwrap_err(),
        ),
    ];
    for (form, refusal) in refusals {
        assert!(is_coverage_refusal(refusal.message()), "{form}: {refusal}");
    }
    // A run that meets no coverage answers, and its JSON is a checked answer's, with no
    // `checked` member.
    let answered = backend()
        .execute_json(ExecuteRequest::new(parse_pattern("Lblfin{}()").unwrap()))
        .unwrap();
    let answered: serde_json::Value = serde_json::from_str(&answered).unwrap();
    assert!(answered.get("checked").is_none(), "{answered:#}");
}

/// A session seeded with the loaded definition holds no text (`Backend::from_internalized`, the
/// fuzzer's and wasm's ordered route): its raw stepping still runs, and reaches fin(), but every
/// JSON response says `"checked": false`, and `checks_runs` says so to a host of the typed
/// responses, so its final never reads as a checked answer.
#[test]
fn a_session_holding_no_text_answers_unchecked() {
    let syntax = parse_definition(MET_COVERAGE_MID_TEXT).unwrap();
    let backend = || {
        Backend::from_internalized(
            Backend::internalize_definition(&syntax, "NJCOV3-MID").unwrap(),
            BackendOptions::DEFAULT,
        )
        .unwrap()
    };
    assert!(!backend().checks_runs(None).unwrap());
    let raw = backend().execute_kore(ExecuteRequest::new(go())).unwrap();
    assert_eq!(raw.leaves.len(), 1);
    let responses = [
        (
            "execute",
            backend().execute_json(ExecuteRequest::new(go())).unwrap(),
        ),
        (
            "search",
            backend().search_json(SearchRequest::new(go())).unwrap(),
        ),
        (
            "search paths",
            backend()
                .search_paths_json(SearchRequest::new(go()))
                .unwrap(),
        ),
        (
            "search pattern",
            backend()
                .search_pattern_json(SearchPatternRequest::new(
                    go(),
                    parse_pattern("Lblfin{}()").unwrap(),
                ))
                .unwrap(),
        ),
        (
            "search pattern paths",
            backend()
                .search_pattern_paths_json(SearchPatternRequest::new(
                    go(),
                    parse_pattern("Lblfin{}()").unwrap(),
                ))
                .unwrap(),
        ),
    ];
    for (form, response) in responses {
        let response: serde_json::Value = serde_json::from_str(&response).unwrap();
        assert_eq!(response["checked"], false, "{form}: {response:#}");
    }
    let held = Backend::new(
        MET_COVERAGE_MID_TEXT,
        "NJCOV3-MID".to_owned(),
        BackendOptions::DEFAULT,
    )
    .unwrap();
    assert!(held.checks_runs(None).unwrap());
}

/// OVLCOV over the facade: c4536's midway variant (the kore-rpc server's pin
/// `execute_withholds_an_overload_axiom_meet_in_both_modes`) adds sumEE(X, inj2(Y)) => d, which
/// the step applies at the start, so the start, where the overload axiom's left side may meet
/// the state undecided, is only visited and d is the one end. A session holding the text refuses
/// in both modes, the overload watch taking no strict stop.
#[test]
fn a_session_holding_the_text_refuses_an_overload_meet_in_both_modes() {
    let name = "c4536-t197written-twin-ovldown-inj2";
    let directory = std::env::var_os("KRS_KORE_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore")
        })
        .join("native/controls")
        .join(name);
    let control = std::fs::read_to_string(directory.join(format!("{name}.kore"))).unwrap();
    let start = std::fs::read_to_string(directory.join("start.kore")).unwrap();
    let midway = control.replace(
        "endmodule []",
        r"  symbol Lbld{}() : SortE{} [constructor{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, Lbld{}())) []
  axiom{} \rewrites{SortE{}} (LblsumEE{}(X:SortE{}, inj2{SortV{}, SortE{}}(Y:SortV{})), Lbld{}()) []
endmodule []",
    );
    assert_ne!(midway, control, "c4536's text closes with `endmodule []`");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let mut backend =
            Backend::new(&midway, name.to_uppercase(), BackendOptions::DEFAULT).unwrap();
        let refusal = backend
            .execute_kore(ExecuteRequest {
                reading_mode: mode,
                ..ExecuteRequest::new(parse_pattern(&start).unwrap())
            })
            .map(drop)
            .unwrap_err();
        let message = refusal.message();
        assert!(
            message.starts_with("undecided text: ")
                && message.contains(tickets::UNDECIDED)
                && message.contains("overload-axiom-meet-undecided"),
            "{mode:?}: {message}"
        );
    }
}
