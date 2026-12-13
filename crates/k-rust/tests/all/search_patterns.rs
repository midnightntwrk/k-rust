//! Equivalence and isolation tests for multi-pattern search (`Backend::search_patterns_kore`):
//! verifies bit-for-bit parity against individual `Backend::search_pattern_kore` calls on
//! deterministic and branching graphs, isolated `path_facts` / unsupported hooks / chosen values,
//! fresh-variable minting and symbolic-state fallback parity, early exit on `max_results`, and
//! out-of-range MInt literal partitioning.

use k_rust::{
    backend::{
        Backend, BackendOptions, IncompleteSearchOutput, ReadingModeArg, SearchPatternRequest,
        SearchPatternsRequest, SearchTypeArg,
    },
    kore::parser::parse_pattern,
};

const BRANCHING_DEFINITION: &str = r#"[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortS{} []
  symbol step{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
  symbol done{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
  symbol start{}() : SortS{} [constructor{}(), functional{}()]
  symbol left{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
  symbol right{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
  symbol join{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
  symbol alt{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
  hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
  hooked-symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]

  // Deterministic chain: step(0) -> step(1) -> step(2) -> done(2)
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(
      step{}(I:SortInt{}),
      \equals{SortBool{}, SortS{}}(lt{}(I:SortInt{}, \dv{SortInt{}}("2")), \dv{SortBool{}}("true"))
    ),
    step{}(add{}(I:SortInt{}, \dv{SortInt{}}("1")))
  ) [label{}("inc")]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(step{}(\dv{SortInt{}}("2")), \top{SortS{}}()),
    done{}(\dv{SortInt{}}("2"))
  ) [label{}("finish")]

  // Branching / diamond graph:
  //   start() -> left(1) | right(2)
  //   left(1) -> join(10)
  //   right(2) -> join(10) | alt(20)
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(start{}(), \top{SortS{}}()),
    left{}(\dv{SortInt{}}("1"))
  ) [label{}("go-left")]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(start{}(), \top{SortS{}}()),
    right{}(\dv{SortInt{}}("2"))
  ) [label{}("go-right")]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(left{}(\dv{SortInt{}}("1")), \top{SortS{}}()),
    join{}(\dv{SortInt{}}("10"))
  ) [label{}("left-join")]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(right{}(\dv{SortInt{}}("2")), \top{SortS{}}()),
    join{}(\dv{SortInt{}}("10"))
  ) [label{}("right-join")]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(right{}(\dv{SortInt{}}("2")), \top{SortS{}}()),
    alt{}(\dv{SortInt{}}("20"))
  ) [label{}("right-alt")]
endmodule []"#;

fn assert_batch_matches_individual(
    backend: &mut Backend,
    initial: &str,
    targets: &[&str],
    search_type: SearchTypeArg,
    max_depth: Option<u64>,
    max_results: Option<usize>,
    reading_mode: ReadingModeArg,
) {
    let initial_pattern = parse_pattern(initial).unwrap();
    let target_patterns: Vec<_> = targets
        .iter()
        .map(|target| parse_pattern(target).unwrap())
        .collect();

    let individual: Vec<_> = target_patterns
        .iter()
        .map(|target| {
            backend
                .search_pattern_kore(SearchPatternRequest {
                    search_type,
                    max_depth,
                    max_results,
                    reading_mode,
                    ..SearchPatternRequest::new(initial_pattern.clone(), target.clone())
                })
                .unwrap()
        })
        .collect();

    let batched = backend
        .search_patterns_kore(SearchPatternsRequest {
            search_type,
            max_depth,
            max_results,
            reading_mode,
            ..SearchPatternsRequest::new(initial_pattern, target_patterns)
        })
        .unwrap();

    assert_eq!(batched.results.len(), targets.len());
    for (i, (item, expected)) in batched.results.iter().zip(&individual).enumerate() {
        assert_eq!(
            &item.response, expected,
            "target[{i}] ({}) mismatch on {initial} {search_type:?} depth={max_depth:?} results={max_results:?} mode={reading_mode:?}",
            targets[i]
        );
        assert_eq!(
            serde_json::to_value(&item.response).unwrap(),
            serde_json::to_value(expected).unwrap(),
            "target[{i}] JSON mismatch"
        );
    }
}

/// Multi-pattern search matches individual `search_pattern_kore` bit-for-bit on deterministic
/// chains and branching/diamond graphs across search types, depths, and result bounds.
#[test]
fn search_patterns_matches_single_pattern_runs_on_deterministic_and_branching_graphs() {
    let mut backend = Backend::new(BRANCHING_DEFINITION, "MAIN", BackendOptions::DEFAULT).unwrap();

    let det_targets = [
        r#"step{}(\dv{SortInt{}}("0"))"#,
        r#"step{}(\dv{SortInt{}}("1"))"#,
        r#"step{}(X:SortInt{})"#,
        r#"done{}(\dv{SortInt{}}("2"))"#,
        r#"done{}(\dv{SortInt{}}("999"))"#,
    ];
    let branch_targets = [
        r#"start{}()"#,
        r#"left{}(X:SortInt{})"#,
        r#"right{}(\dv{SortInt{}}("2"))"#,
        r#"join{}(V:SortInt{})"#,
        r#"alt{}(\dv{SortInt{}}("20"))"#,
        r#"done{}(\dv{SortInt{}}("0"))"#,
    ];

    for search_type in [
        SearchTypeArg::Final,
        SearchTypeArg::All,
        SearchTypeArg::OneStep,
        SearchTypeArg::OneOrMoreSteps,
    ] {
        for max_depth in [None, Some(1), Some(2)] {
            for max_results in [None, Some(1), Some(2)] {
                assert_batch_matches_individual(
                    &mut backend,
                    r#"step{}(\dv{SortInt{}}("0"))"#,
                    &det_targets,
                    search_type,
                    max_depth,
                    max_results,
                    ReadingModeArg::Default,
                );
                assert_batch_matches_individual(
                    &mut backend,
                    r#"start{}()"#,
                    &branch_targets,
                    search_type,
                    max_depth,
                    max_results,
                    ReadingModeArg::Default,
                );
            }
        }
    }
}

/// Target-specific `path_facts` (implementation-chosen values, unsupported hooks, undecided
/// matches) are completely isolated from the shared graph and from sibling targets.
#[test]
fn search_patterns_isolates_path_facts_and_unsupported_hooks_across_targets() {
    const DEFINITION: &str = r#"[]
    module MAIN
      hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
      hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
      sort SortS{} []
      symbol start{}() : SortS{} [constructor{}(), functional{}()]
      symbol done{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
      hooked-symbol float2int{}(SortFloat{}) : SortInt{} [function{}(), hook{}("FLOAT.float2int")]
      hooked-symbol mystery{}(SortInt{}) : SortInt{} [function{}(), hook{}("UNSUPPORTED.mystery")]
      axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(start{}(), \top{SortS{}}()),
        done{}(\dv{SortInt{}}("2"))
      ) [label{}("finish")]
    endmodule []"#;

    let mut backend = Backend::new(DEFINITION, "MAIN", BackendOptions::DEFAULT).unwrap();
    // Target 0: notes an implementation-chosen value (`float-rounding` on `2.5`).
    let chosen_target = r#"\and{SortS{}}(
        done{}(X:SortInt{}),
        \equals{SortInt{}, SortS{}}(X:SortInt{}, float2int{}(\dv{SortFloat{}}("2.5")))
    )"#;
    // Target 1: notes an unsupported hook (`UNSUPPORTED.mystery`).
    let unsupported_target = r#"\and{SortS{}}(
        done{}(X:SortInt{}),
        \equals{SortInt{}, SortS{}}(mystery{}(X:SortInt{}), \dv{SortInt{}}("1"))
    )"#;
    // Target 2: clean target that should see neither chosen values nor unsupported hooks.
    let clean_target = r#"done{}(Y:SortInt{})"#;

    let targets = [chosen_target, unsupported_target, clean_target];
    assert_batch_matches_individual(
        &mut backend,
        "start{}()",
        &targets,
        SearchTypeArg::Final,
        Some(10),
        None,
        ReadingModeArg::Default,
    );

    let batched = backend
        .search_patterns_kore(SearchPatternsRequest {
            search_type: SearchTypeArg::Final,
            max_depth: Some(10),
            ..SearchPatternsRequest::new(
                parse_pattern("start{}()").unwrap(),
                targets.iter().map(|t| parse_pattern(t).unwrap()).collect(),
            )
        })
        .unwrap();

    let chosen_resp = &batched.results[0].response;
    let unsupported_resp = &batched.results[1].response;
    let clean_resp = &batched.results[2].response;

    assert!(
        !chosen_resp.implementation_chosen_values.is_empty(),
        "target 0 should record float-rounding chosen value: {chosen_resp:?}"
    );
    assert!(
        chosen_resp.unsupported_hooks.is_empty(),
        "target 0 must not be tainted by target 1's unsupported hook: {chosen_resp:?}"
    );

    assert!(
        !unsupported_resp.unsupported_hooks.is_empty(),
        "target 1 should record unsupported hook: {unsupported_resp:?}"
    );
    assert!(
        unsupported_resp.implementation_chosen_values.is_empty(),
        "target 1 must not be tainted by target 0's chosen value: {unsupported_resp:?}"
    );

    assert_eq!(clean_resp.matches.len(), 1, "{clean_resp:?}");
    assert!(
        clean_resp.implementation_chosen_values.is_empty(),
        "clean target must not be tainted by target 0: {clean_resp:?}"
    );
    assert!(
        clean_resp.unsupported_hooks.is_empty(),
        "clean target must not be tainted by target 1: {clean_resp:?}"
    );
    assert!(clean_resp.incomplete.is_empty(), "{clean_resp:?}");
}

/// When the shared graph mints fresh variables (via an existential/unbound RHS variable) or
/// explores symbolic states, targets introducing extra variable names fall back cleanly to
/// individual runs and preserve bit-for-bit parity with `search_pattern_kore`.
#[test]
fn search_patterns_fresh_variable_minting_and_symbolic_state_fallback_parity() {
    const DEFINITION: &str = r#"[]
    module MAIN
      hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
      sort SortS{} []
      symbol seed{}() : SortS{} [constructor{}(), functional{}()]
      symbol boxed{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
      symbol pair{}(SortInt{}, SortInt{}) : SortS{} [constructor{}(), functional{}()]
      axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(seed{}(), \top{SortS{}}()),
        \exists{SortS{}}(F:SortInt{}, boxed{}(F:SortInt{}))
      ) [label{}("mint-one")]
      axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(boxed{}(A:SortInt{}), \top{SortS{}}()),
        \exists{SortS{}}(G:SortInt{}, pair{}(A:SortInt{}, G:SortInt{}))
      ) [label{}("mint-two")]
    endmodule []"#;

    let mut backend = Backend::new(DEFINITION, "MAIN", BackendOptions::DEFAULT).unwrap();
    // Mix of ground target, fresh-colliding target variable names (`Ex-hF-b0`, `Ex-hG-b1`), and
    // ordinary variable targets.
    let targets = [
        r#"seed{}()"#,
        r#"boxed{}(Ex-hF-b0:SortInt{})"#,
        r#"pair{}(X:SortInt{}, Y:SortInt{})"#,
        r#"pair{}(F:SortInt{}, Ex-hG-b1:SortInt{})"#,
    ];
    for search_type in [SearchTypeArg::Final, SearchTypeArg::All] {
        assert_batch_matches_individual(
            &mut backend,
            "seed{}()",
            &targets,
            search_type,
            Some(5),
            None,
            ReadingModeArg::Default,
        );
        // Also starting from a symbolic initial state.
        assert_batch_matches_individual(
            &mut backend,
            "boxed{}(N:SortInt{})",
            &[
                r#"boxed{}(N:SortInt{})"#,
                r#"pair{}(N:SortInt{}, Extra:SortInt{})"#,
                r#"pair{}(A:SortInt{}, Ex-hG-b0:SortInt{})"#,
            ],
            search_type,
            Some(5),
            None,
            ReadingModeArg::Default,
        );
    }
}

/// Shared search exits immediately once every target reaches `max_results: Some(1)` (even on an
/// unbounded non-terminating counter graph), and snapshots per-target early stops accurately when
/// targets reach their bound at different depths.
#[test]
fn search_patterns_early_exit_when_all_targets_reach_max_results_and_mixed_early_stop() {
    const COUNTER: &str = r#"[]
    module COUNTER
      hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
      sort SortS{} []
      symbol count{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
      hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{}
        [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
      axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(count{}(I:SortInt{}), \top{SortS{}}()),
        count{}(add{}(I:SortInt{}, \dv{SortInt{}}("1")))
      ) [label{}("tick")]
    endmodule []"#;

    let mut backend = Backend::new(COUNTER, "COUNTER", BackendOptions::DEFAULT).unwrap();

    // Unbounded depth (`max_depth: None`) on an infinite counter: terminates only because both
    // targets reach `max_results: Some(1)` by depth 2.
    let all_hit_targets = [r#"count{}(\dv{SortInt{}}("0"))"#, r#"count{}(\dv{SortInt{}}("2"))"#];
    assert_batch_matches_individual(
        &mut backend,
        r#"count{}(\dv{SortInt{}}("0"))"#,
        &all_hit_targets,
        SearchTypeArg::All,
        None,
        Some(1),
        ReadingModeArg::Default,
    );

    // Mixed early stop: target 0 hits at depth 1 (ResultBound), target 1 hits at depth 3
    // (ResultBound), target 2 misses up to depth 4 (DepthBound).
    let mixed_targets = [
        r#"count{}(\dv{SortInt{}}("1"))"#,
        r#"count{}(\dv{SortInt{}}("3"))"#,
        r#"count{}(\dv{SortInt{}}("99"))"#,
    ];
    assert_batch_matches_individual(
        &mut backend,
        r#"count{}(\dv{SortInt{}}("0"))"#,
        &mixed_targets,
        SearchTypeArg::All,
        Some(4),
        Some(1),
        ReadingModeArg::Default,
    );

    let batched = backend
        .search_patterns_kore(SearchPatternsRequest {
            search_type: SearchTypeArg::All,
            max_depth: Some(4),
            max_results: Some(1),
            ..SearchPatternsRequest::new(
                parse_pattern(r#"count{}(\dv{SortInt{}}("0"))"#).unwrap(),
                mixed_targets
                    .iter()
                    .map(|t| parse_pattern(t).unwrap())
                    .collect(),
            )
        })
        .unwrap();
    assert_eq!(batched.results[0].response.matches.len(), 1);
    assert_eq!(batched.results[0].response.matches[0].state.depth, 1);
    assert_eq!(
        batched.results[0].response.incomplete,
        vec![IncompleteSearchOutput::ResultBound],
        "target 0 must stop at ResultBound without depth-4 DepthBound"
    );
    assert_eq!(batched.results[1].response.matches.len(), 1);
    assert_eq!(batched.results[1].response.matches[0].state.depth, 3);
    assert_eq!(
        batched.results[1].response.incomplete,
        vec![IncompleteSearchOutput::ResultBound],
        "target 1 must stop at ResultBound without depth-4 DepthBound"
    );
    assert!(batched.results[2].response.matches.is_empty());
    assert!(
        batched.results[2]
            .response
            .incomplete
            .iter()
            .any(|entry| matches!(entry, IncompleteSearchOutput::DepthBound { .. })),
        "target 2 must reach DepthBound: {:?}",
        batched.results[2].response.incomplete
    );
}

/// Targets introducing an out-of-range MInt literal not present in the initial state are
/// partitioned out of the shared graph so their `mint-literal-out-of-range` reading never taints
/// sibling targets (in both default and strict reading modes).
#[test]
fn search_patterns_partitions_out_of_range_mint_literals() {
    const MINT_DEF: &str = r#"[]
    module MAIN
      hooked-sort SortMInt{S} [hook{}("MINT.MInt"), hasDomainValues{}()]
      hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
      sort Sort8{} []
      sort SortS{} []
      symbol start{}() : SortS{} [constructor{}(), functional{}()]
      symbol hold{}(SortMInt{Sort8{}}) : SortS{} [constructor{}(), functional{}()]
      axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, hold{}(X:SortMInt{Sort8{}}))) [functional{}()]
      axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(\top{SortS{}}(), start{}()),
        \and{SortS{}}(\top{SortS{}}(), hold{}(\dv{SortMInt{Sort8{}}}("0p8")))
      ) [label{}("to-zero")]
    endmodule []"#;

    let mut backend = Backend::new(MINT_DEF, "MAIN", BackendOptions::DEFAULT).unwrap();
    // `256p8` is out of range for width 8 (`residue` == `0p8` in default mode, open in strict);
    // `0p8` is in range and takes no reading.
    let targets = [
        r#"hold{}(\dv{SortMInt{Sort8{}}}("256p8"))"#,
        r#"hold{}(\dv{SortMInt{Sort8{}}}("0p8"))"#,
    ];
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        assert_batch_matches_individual(
            &mut backend,
            "start{}()",
            &targets,
            SearchTypeArg::Final,
            Some(5),
            None,
            mode,
        );
    }

    // In default mode, the out-of-range target carries `mint-literal-out-of-range` while the
    // in-range target matches cleanly without any `mint-literal-out-of-range` reading.
    let default = backend
        .search_patterns_kore(SearchPatternsRequest {
            search_type: SearchTypeArg::Final,
            max_depth: Some(5),
            reading_mode: ReadingModeArg::Default,
            ..SearchPatternsRequest::new(
                parse_pattern("start{}()").unwrap(),
                targets.iter().map(|t| parse_pattern(t).unwrap()).collect(),
            )
        })
        .unwrap();
    assert_eq!(default.results[0].response.matches.len(), 1);
    assert!(
        default.results[0]
            .response
            .readings
            .iter()
            .any(|r| r.parameter == "mint-literal-out-of-range"),
        "{default:#?}"
    );
    assert_eq!(default.results[1].response.matches.len(), 1, "{default:#?}");
    assert!(
        !default.results[1]
            .response
            .readings
            .iter()
            .any(|r| r.parameter == "mint-literal-out-of-range"),
        "{default:#?}"
    );

    // In strict mode, the out-of-range target stops at depth 0 on `mint-literal-out-of-range`
    // while the in-range target still matches cleanly at depth 0 without any reading.
    let strict = backend
        .search_patterns_kore(SearchPatternsRequest {
            search_type: SearchTypeArg::All,
            max_depth: Some(5),
            reading_mode: ReadingModeArg::Strict,
            ..SearchPatternsRequest::new(
                parse_pattern(r#"hold{}(\dv{SortMInt{Sort8{}}}("0p8"))"#).unwrap(),
                targets.iter().map(|t| parse_pattern(t).unwrap()).collect(),
            )
        })
        .unwrap();
    assert!(strict.results[0].response.matches.is_empty());
    assert!(!strict.results[0].response.incomplete.is_empty());
    assert_eq!(strict.results[1].response.matches.len(), 1, "{strict:#?}");
    assert!(strict.results[1].response.incomplete.is_empty());
    assert!(strict.results[1].response.readings.is_empty());
}

/// Edge cases: empty `targets` returns an empty result list cleanly, and `max_results: Some(0)`
/// matches individual `search_pattern_kore` bit-for-bit without stepping the graph.
#[test]
fn search_patterns_handles_empty_targets_and_zero_max_results() {
    let mut backend = Backend::new(BRANCHING_DEFINITION, "MAIN", BackendOptions::DEFAULT).unwrap();

    let empty = backend
        .search_patterns_kore(SearchPatternsRequest::new(
            parse_pattern("start{}()").unwrap(),
            Vec::new(),
        ))
        .unwrap();
    assert!(empty.results.is_empty(), "{empty:?}");

    assert_batch_matches_individual(
        &mut backend,
        "start{}()",
        &[r#"start{}()"#, r#"join{}(V:SortInt{})"#],
        SearchTypeArg::All,
        Some(5),
        Some(0),
        ReadingModeArg::Default,
    );
    assert_batch_matches_individual(
        &mut backend,
        "start{}()",
        &[r#"join{}(V:SortInt{})"#],
        SearchTypeArg::Final,
        Some(5),
        Some(0),
        ReadingModeArg::Default,
    );
}
