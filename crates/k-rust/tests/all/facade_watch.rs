//! Lane FACADEWATCH (k-rust-a8's ruling (A) of 2026-12-05): the Backend facade's execute and
//! search requests watch every state the run visits against the text the session holds, as the
//! kore-rpc server's `execute` does, and refuse where a state meets a coverage or an overload
//! axiom of the text; a session that holds no text answers unchecked, and its JSON responses say
//! so (`"checked": false`).

use k_rust::{
    backend::{
        Backend, BackendErrorKind, BackendOptions, ExecuteRequest, ReadingModeArg,
        SearchPatternRequest, SearchRequest,
    },
    direct_answer::tickets,
    kore::parser::{parse_definition, parse_pattern},
};

/// whole_text's `MET_COVERAGE_INJ_TEXT` with one more rule, out(X) => fin(), as the kore-rpc
/// server's pin `execute_refuses_a_coverage_the_run_meets_at_an_intermediate_state` reads it:
/// the run from go() visits out(f(inj(h(b())))), which holds h's application at a position the
/// rules' patterns cover by generator forms, and ends at fin(), which holds none, so only a watch
/// over the visited states finds the coverage. The module alone; the
/// text is [`met_coverage_mid_text`].
const MET_COVERAGE_MID_MODULE: &str = r#"module NJCOV3-MID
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

/// The text of [`MET_COVERAGE_MID_MODULE`] alone.
fn met_coverage_mid_text() -> String {
    format!("[]\n{MET_COVERAGE_MID_MODULE}")
}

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
            &met_coverage_mid_text(),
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
        // The refusal is typed, with its ticket, so a host tells it from a failure of the
        // backend; no end of this run carries an open deferred-definedness atom.
        assert_eq!(
            refusal.kind(),
            Some(BackendErrorKind::UndecidedText {
                ticket: tickets::NOJUNK_COVERAGE,
                open_definedness: false,
            }),
            "{form}: {refusal}"
        );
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
    let syntax = parse_definition(&met_coverage_mid_text()).unwrap();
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
        &met_coverage_mid_text(),
        "NJCOV3-MID".to_owned(),
        BackendOptions::DEFAULT,
    )
    .unwrap();
    assert!(held.checks_runs(None).unwrap());
}

/// The text of `TEST`, with `value` and `pair` and the `constructor{}()` `\or` whose `pair`
/// operand is `generator` (lane NJROUTES's text).
fn no_junk_text(generator: &str) -> String {
    format!(
        r"[]
module TEST
  sort SortK{{}} []
  symbol value{{}}() : SortK{{}} [constructor{{}}()]
  symbol pair{{}}(SortK{{}}, SortK{{}}) : SortK{{}} [constructor{{}}()]
  axiom{{}} \or{{SortK{{}}}} (value{{}}(), {generator}, \bottom{{SortK{{}}}}()) [constructor{{}}()]
endmodule []"
    )
}

/// k-rust-a8's ruling (B) of 2026-12-05, the minimal form: `kore-simplify` and
/// `kore-match-disjunction` read the whole text first and refuse where it refuses, since a step
/// taken because no sentence is read that says otherwise is no consequence of the theory. Over
/// the text whose `\or` lists `pair`'s diagonal alone, an axiom the load sets aside and no
/// reader reads, each refuses naming the form and writes nothing; over the listing of `pair`'s
/// whole image each answers.
#[test]
fn kore_simplify_and_match_disjunction_refuse_at_a_sentence_no_reader_reads() {
    let directory =
        std::env::temp_dir().join(format!("k-rust-facade-watch-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let pattern = directory.join("value.kore");
    std::fs::write(&pattern, "value{}()").unwrap();
    let run = |text: &str, command: &str| {
        let definition = directory.join("definition.kore");
        std::fs::write(&definition, text).unwrap();
        let mut invocation = std::process::Command::new(env!("CARGO_BIN_EXE_krust"));
        invocation
            .arg(command)
            .arg(&definition)
            .args(["--module", "TEST"]);
        if command == "kore-simplify" {
            invocation.arg("--pattern").arg(&pattern);
        } else {
            invocation
                .arg("--disjunction")
                .arg(&pattern)
                .arg("--match")
                .arg(&pattern);
        }
        invocation
            .env_remove("KRUST_READING_MODE")
            .stdin(std::process::Stdio::null())
            .output()
            .unwrap()
    };
    let diagonal = no_junk_text(r"\exists{SortK{}} (X:SortK{}, pair{}(X:SortK{}, X:SortK{}))");
    let listing = no_junk_text(
        r"\exists{SortK{}} (X:SortK{}, \exists{SortK{}} (Y:SortK{}, pair{}(X:SortK{}, Y:SortK{})))",
    );
    for command in ["kore-simplify", "kore-match-disjunction"] {
        let refused = run(&diagonal, command);
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(
            !refused.status.success()
                && refused.stdout.is_empty()
                && stderr.contains(tickets::UNREAD_CONSTRUCTOR_AXIOM)
                && stderr.contains("(constructor-axiom-unread)"),
            "{command}: {refused:?}"
        );
        let answered = run(&listing, command);
        assert!(
            answered.status.success() && !answered.stdout.is_empty(),
            "{command}: {answered:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&directory);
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

/// A run stopped by its poll bound while it normalizes a successor: f's one equation covers D's
/// one generator d at f's argument, and the step go() => g(f(loop(s(..s(z())..)))) builds a
/// successor whose evaluation counts loop down through the s's to loop(z()) = d(). The
/// `poll-bound` leaf keeps that successor as it stood when the bound stopped it, so loop's
/// application stands at f's covered argument unevaluated only because the evaluation had not
/// reached it. A leaf whose halt fails the run is no end the run met: the request answers the
/// leaf and its halt, not the coverage, which would have masked it (as it masked a poll-bound leaf
/// in every legacy case of the native kore.k). Every bound up to past the successor's
/// normalization is asked; some stop with loop's application in the leaf.
#[test]
fn a_session_holding_the_text_answers_a_poll_bound_leaf_not_a_coverage_it_holds() {
    fn applies(pattern: &k_rust::kore::ast::Pattern, name: &str) -> bool {
        matches!(pattern, k_rust::kore::ast::Pattern::Application { symbol, .. } if &*symbol.name == name)
            || k_rust::kore::walk::children(pattern)
                .into_iter()
                .any(|child| applies(child, name))
    }
    let mut start = "Lblz{}()".to_owned();
    for _ in 0..200 {
        start = format!("Lbls{{}}({start})");
    }
    let text = format!(
        r"[]
module LEAF-HALT-COVERAGE
  sort SortD{{}} []
  sort SortE{{}} []
  sort SortP{{}} []
  symbol Lbld{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{}} \or{{SortD{{}}}} (Lbld{{}}(), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  symbol Lblz{{}}() : SortE{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbls{{}}(SortE{{}}) : SortE{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblloop{{}}(SortE{{}}) : SortD{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblloop{{}}(K0:SortE{{}}))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortE{{}}, R}} (X0:SortE{{}}, Lbls{{}}(X:SortE{{}})), \top{{R}} ())), \equals{{SortD{{}}, R}} (Lblloop{{}}(X0:SortE{{}}), \and{{SortD{{}}}} (Lblloop{{}}(X:SortE{{}}), \top{{SortD{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortE{{}}, R}} (X0:SortE{{}}, Lblz{{}}()), \top{{R}} ())), \equals{{SortD{{}}, R}} (Lblloop{{}}(X0:SortE{{}}), \and{{SortD{{}}}} (Lbld{{}}(), \top{{SortD{{}}}} ()))) []
  symbol Lblgo{{}}() : SortP{{}} []
  symbol Lbla{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblg{{}}(SortP{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblf{{}}(SortD{{}}) : SortP{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblf{{}}(K0:SortD{{}}))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lbld{{}}()), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (Lbla{{}}(), \top{{SortP{{}}}} ()))) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblg{{}}(Lblf{{}}(Lblloop{{}}({start})))) []
endmodule []
"
    );
    let backend = || {
        Backend::new(
            &text,
            "LEAF-HALT-COVERAGE".to_owned(),
            BackendOptions::DEFAULT,
        )
        .unwrap()
    };
    // Unbounded, the run ends at g(a()).
    let full = backend().execute_kore(ExecuteRequest::new(go())).unwrap();
    assert_eq!(full.leaves.len(), 1, "{:?}", full.leaves);
    assert!(
        !applies(&full.leaves[0].state, "Lblloop"),
        "{:?}",
        full.leaves[0].state
    );
    let mut stopped_at_loop = 0;
    for polls in 1..=full.polls {
        let request = ExecuteRequest {
            max_polls: Some(polls),
            ..ExecuteRequest::new(go())
        };
        let result = backend()
            .execute_kore(request)
            .unwrap_or_else(|refusal| panic!("max_polls {polls}: {refusal}"));
        let last = result.leaves.last().unwrap();
        if matches!(last.reason, k_rust::backend::HaltReasonOutput::PollBound)
            && applies(&last.state, "Lblloop")
        {
            stopped_at_loop += 1;
        }
    }
    assert!(
        stopped_at_loop > 0,
        "no bound stopped the run at loop's application"
    );
}
