//! State matches, committed transitions and rule windows through the facade
//! (docs/compatibility.md, "State matches", "Committed transitions", "Rule windows"): an execute
//! request that sets `match_states` receives a summary of the verdicts of every state the run
//! reached against a pattern, one that sets `collect_committed` beside `collect_coverage`
//! receives the rewrite rules whose successor the run committed to, and one that sets
//! `collect_windows` beside it the sequences of rules some path committed to as consecutive
//! steps. None changes any other field of the result.

use k_rust::{
    backend::{
        Backend, BackendOptions, ChainCompletionOutput, ChainMatchesOutput, ChainRequest,
        ChainStepRequest, ExecuteRequest, KoreExecutionResult, ReadingModeArg,
        ResultModalityOutput, SearchPatternRequest, SearchTypeArg, StateMatchOutput,
        StateMatchRequest, StateMatchesOutput, UndecidedMatchReasonOutput,
    },
    builtin::embedded,
    kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
    kore::{ast::Pattern, json, parser::parse_pattern},
    outer::{LoadOptions, ResolvedSource, load_with_options},
};

#[path = "../support/shared.rs"]
mod shared;

const SOURCE: &str = include_str!("../fixtures/state-matches/match.k");

/// The KORE of `SOURCE`, compiled once per process.
fn definition_kore() -> std::sync::Arc<String> {
    static KORE: shared::Shared<String> = shared::Shared::new();
    KORE.get(|| {
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = load_with_options(
            ResolvedSource::new("match.k", SOURCE),
            "MATCH",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust.excluded_module_attribute().into(),
                ],
                ..LoadOptions::default()
            },
        )
        .unwrap();
        compile_loaded_definition(&loaded, CompileOptions::default())
            .unwrap()
            .definition_kore
    })
}

fn backend() -> Backend {
    Backend::new(&definition_kore(), "MATCH", BackendOptions::DEFAULT).unwrap()
}

fn int(value: i64) -> String {
    format!("\\dv{{SortInt{{}}}}(\"{value}\")")
}

/// The initial configuration of `program` (`go(5)` is `("go", 5)`).
fn initial(program: (&str, i64)) -> String {
    let (head, argument) = program;
    format!(
        "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortPgm{{}}, SortKItem{{}}}}(Lbl{head}{{}}({})), dotk{{}}())), Lbl'-LT-'out'-GT-'{{}}({}), Lbl'-LT-'generatedCounter'-GT-'{{}}({}))",
        int(argument),
        int(0),
        int(0)
    )
}

/// A configuration pattern: `k` in the `<k>` cell, `out` in `<out>`, any counter.
fn top(k: &str, out: &str) -> String {
    format!(
        "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}({k}), Lbl'-LT-'out'-GT-'{{}}({out}), VarGC:SortGeneratedCounterCell{{}})"
    )
}

/// `<k> head(argument) ~> _ </k>` with any `<out>`; a `Pgm` head takes an injection.
fn head(head: &str, argument: i64, pgm: bool) -> String {
    let item = format!("Lbl{head}{{}}({})", int(argument));
    let item = if pgm {
        format!("inj{{SortPgm{{}}, SortKItem{{}}}}({item})")
    } else {
        item
    };
    top(
        &format!("kseq{{}}({item}, VarREST:SortK{{}})"),
        "VarO:SortInt{}",
    )
}

/// `<k> .K </k> <out> out </out>`.
fn done(out: i64) -> String {
    top("dotk{}()", &int(out))
}

/// `<k> .K </k> <out> O </out>` requires `O ==K lettered()`, a condition whose value rests on
/// the tie `Float2Int(2.5)`, which the definition leaves open (class `float-rounding`): k-rust
/// rounds it in execution mode, and leaves it unevaluated in proof mode. (Moved: it read the
/// letter case `Base2String` writes, now the decided reading base2string-letter-case, recorded
/// and no mark. Moved before: the condition read
/// `keys_list(1 |-> 0 2 |-> 0)[0]`, whose order is now the open point collection-member-order,
/// kk:t451-collection-member-order, which a state match's work, holding in every reading, leaves
/// unevaluated in execution mode too.)
fn open_requires() -> String {
    format!(
        "\\and{{SortGeneratedTopCell{{}}}}({}, \\equals{{SortBool{{}}, SortGeneratedTopCell{{}}}}(Lbl'UndsEqlsEqls'K'Unds'{{}}(kseq{{}}(inj{{SortInt{{}}, SortKItem{{}}}}(VarO:SortInt{{}}), dotk{{}}()), kseq{{}}(inj{{SortInt{{}}, SortKItem{{}}}}(Lbllettered{{}}()), dotk{{}}())), \\dv{{SortBool{{}}}}(\"true\")))",
        top("dotk{}()", "VarO:SortInt{}"),
    )
}

fn request(program: (&str, i64), modality: ResultModalityOutput) -> ExecuteRequest {
    ExecuteRequest {
        result_modality: modality,
        max_depth: Some(50),
        ..ExecuteRequest::new(parse_pattern(&initial(program)).unwrap())
    }
}

fn matching(
    program: (&str, i64),
    modality: ResultModalityOutput,
    pattern: &str,
    proof_agreement: bool,
) -> ExecuteRequest {
    ExecuteRequest {
        match_states: Some(StateMatchRequest {
            pattern: parse_pattern(pattern).unwrap(),
            proof_agreement,
            chain: None,
        }),
        ..request(program, modality)
    }
}

fn matches(result: &KoreExecutionResult) -> &StateMatchesOutput<Pattern> {
    result
        .state_matches
        .as_ref()
        .expect("the request matched states")
}

fn diagnostic_kinds(found: &StateMatchOutput<Pattern>) -> Vec<String> {
    found
        .diagnostics
        .iter()
        .map(|diagnostic| serde_json::to_value(diagnostic).unwrap()["kind"].to_string())
        .collect()
}

const PROGRAMS: [(&str, i64); 7] = [
    ("go", 5),
    ("mark", 5),
    ("pick", 0),
    ("pick", 1),
    ("undef", 0),
    ("loop", 3),
    ("loop", 0),
];

fn patterns() -> Vec<String> {
    vec![
        head("go", 5, true),
        head("c", 5, false),
        head("b", 5, false),
        head("f", 5, false),
        head("undef", 0, true),
        head("loop", 1, true),
        head("loop", 7, true),
        done(5),
        done(0),
        done(7),
    ]
}

const MODALITIES: [ResultModalityOutput; 2] = [
    ResultModalityOutput::StateSet,
    ResultModalityOutput::PathSet,
];

/// A `state-set` run matches each distinct state once: on `go(5)` it reaches four distinct
/// states (`go(5)`, `b(5)`, the end, `c(5)`) and merges the second arrival at the end; the
/// `path-set` run matches that end twice. A pattern nothing matches is refuted everywhere.
#[test]
fn a_state_set_run_matches_each_distinct_state_once() {
    let mut backend = backend();
    for (modality, expected) in [
        (ResultModalityOutput::StateSet, 4),
        (ResultModalityOutput::PathSet, 5),
    ] {
        let result = backend
            .execute_kore(matching(("go", 5), modality, &head("c", 6, false), false))
            .unwrap();
        let found = matches(&result);
        assert_eq!(
            (found.matched, found.refuted),
            (expected, expected),
            "{modality:?}"
        );
        assert!(found.first_clean_reach.is_none() && found.first_dirty_reach.is_none());
        assert!(found.undecided.is_empty());
    }
    // A pattern of the end reaches it at depth 2, on a clean prefix, and matching stops there.
    let result = backend
        .execute_kore(matching(
            ("go", 5),
            ResultModalityOutput::StateSet,
            &done(5),
            false,
        ))
        .unwrap();
    let reach = matches(&result).first_clean_reach.as_ref().unwrap();
    assert_eq!(reach.depth, 2);
    assert!(reach.diagnostics.is_empty());
    assert_eq!(matches(&result).matched, 3);
}

/// Whether some state of the run reaches `pattern` agrees with `search_pattern_kore` over every
/// reachable state (`--search-all`): a search match with empty constraints exists exactly when
/// the state matches report a reach (clean or not), on every program and pattern of the
/// fixture, in both modalities; and a clean reach's state is one of the search's matched states.
/// The fixture's states are ground and ceil-free, so the verdicts' extra conditions (decided,
/// ceil-free) hold of every search match.
#[test]
fn state_matches_agree_with_search_pattern() {
    let mut backend = backend();
    for program in PROGRAMS {
        for pattern in patterns() {
            let search = backend
                .search_pattern_kore(SearchPatternRequest {
                    search_type: SearchTypeArg::All,
                    max_depth: Some(50),
                    ..SearchPatternRequest::new(
                        parse_pattern(&initial(program)).unwrap(),
                        parse_pattern(&pattern).unwrap(),
                    )
                })
                .unwrap();
            let searched: Vec<String> = search
                .matches
                .iter()
                .filter(|found| found.constraints.is_empty())
                .map(|found| found.state.state.to_string())
                .collect();
            for modality in MODALITIES {
                let result = backend
                    .execute_kore(matching(program, modality, &pattern, true))
                    .unwrap();
                let found = matches(&result);
                let reached =
                    found.first_clean_reach.is_some() || found.first_dirty_reach.is_some();
                assert_eq!(
                    reached,
                    !searched.is_empty(),
                    "{program:?} {modality:?} {pattern}: {found:?}"
                );
                assert!(found.undecided.is_empty(), "{program:?} {pattern}");
                if let Some(reach) = &found.first_clean_reach {
                    assert!(
                        searched.contains(&reach.state.to_string()),
                        "{program:?} {modality:?} {pattern}: {} is no searched state",
                        reach.state
                    );
                }
            }
        }
    }
}

/// The parity on constrained states: from `go(N)` under `N >Int 0`, every reached state holds `N`
/// and the constraint, so `search_pattern_kore` has no match of the end `<out> 5 </out>` with empty
/// constraints, and the state matches report no reach either; they report every state as
/// `undecided-state`, never refuted, since such a state may stand for a configuration that
/// matches (where `N = 5`).
#[test]
fn a_constrained_state_is_undecided_on_both_sides() {
    let mut backend = backend();
    let program = initial(("go", 7)).replace(&int(7), "VarN:SortInt{}");
    let symbolic = format!(
        "\\and{{SortGeneratedTopCell{{}}}}({program}, \\equals{{SortBool{{}}, SortGeneratedTopCell{{}}}}(Lbl'Unds-GT-'Int'Unds'{{}}(VarN:SortInt{{}}, {}), \\dv{{SortBool{{}}}}(\"true\")))",
        int(0)
    );
    let search = backend
        .search_pattern_kore(SearchPatternRequest {
            search_type: SearchTypeArg::All,
            max_depth: Some(50),
            ..SearchPatternRequest::new(
                parse_pattern(&symbolic).unwrap(),
                parse_pattern(&done(5)).unwrap(),
            )
        })
        .unwrap();
    // The search matches no reached state with empty constraints: `<out> N` is no `<out> 5`
    // without the constraint `N = 5`, which a match does not assume.
    assert!(
        search
            .matches
            .iter()
            .all(|found| !found.constraints.is_empty()),
        "{search:?}"
    );
    for modality in MODALITIES {
        let result = backend
            .execute_kore(ExecuteRequest {
                result_modality: modality,
                max_depth: Some(50),
                match_states: Some(StateMatchRequest::new(parse_pattern(&done(5)).unwrap())),
                ..ExecuteRequest::new(parse_pattern(&symbolic).unwrap())
            })
            .unwrap();
        let found = matches(&result);
        assert!(found.first_clean_reach.is_none() && found.first_dirty_reach.is_none());
        assert_eq!(found.refuted, 0, "{found:?}");
        assert_eq!(found.undecided.len(), 1, "{found:?}");
        assert_eq!(
            found.undecided[0].reason,
            UndecidedMatchReasonOutput::UndecidedState
        );
        assert_eq!(found.undecided[0].count, found.matched);
    }
}

/// Matching states and collecting committed transitions change no other field of the result:
/// the JSON text with both options, without `stateMatches` and `coverage.committed`, is the text
/// without them, on every program, in both modalities, with and without a work budget.
#[test]
fn matching_and_committed_change_no_other_field() {
    let mut backend = backend();
    for program in PROGRAMS {
        for modality in MODALITIES {
            for max_work in [None, Some(3)] {
                let plain = ExecuteRequest {
                    collect_coverage: true,
                    max_work,
                    ..request(program, modality)
                };
                let without: serde_json::Value =
                    serde_json::from_str(&backend.execute_json(plain.clone()).unwrap()).unwrap();
                for pattern in [done(5), head("loop", 1, true), open_requires()] {
                    let with = ExecuteRequest {
                        collect_committed: true,
                        match_states: Some(StateMatchRequest {
                            pattern: parse_pattern(&pattern).unwrap(),
                            proof_agreement: true,
                            chain: None,
                        }),
                        ..plain.clone()
                    };
                    let mut with: serde_json::Value =
                        serde_json::from_str(&backend.execute_json(with).unwrap()).unwrap();
                    assert!(with["stateMatches"].is_object());
                    assert!(with["coverage"]["committed"].is_array());
                    with.as_object_mut().unwrap().remove("stateMatches");
                    with["coverage"]
                        .as_object_mut()
                        .unwrap()
                        .remove("committed");
                    assert_eq!(with, without, "{program:?} {modality:?} {max_work:?}");
                }
                assert!(without.get("stateMatches").is_none());
                assert!(without["coverage"].get("committed").is_none());
            }
        }
    }
}

/// A clean arrival merged into a recorded reaching state whose prefix read an
/// implementation-chosen value is reported as the first clean reach, with its own prefix: on
/// `mark(5)` the `me`/`ed` branch, met first, reads one, and the `mf`/`fd` branch reaches the
/// same end at the same depth without one. Both modalities find the clean reach; the `state-set`
/// run finds it only through the merge.
#[test]
fn a_cleaner_merged_arrival_is_reported_as_the_clean_reach() {
    let mut backend = backend();
    for modality in MODALITIES {
        let result = backend
            .execute_kore(matching(("mark", 5), modality, &done(5), false))
            .unwrap();
        let found = matches(&result);
        let dirty = found.first_dirty_reach.as_ref().expect("a dirty reach");
        assert_eq!(dirty.depth, 2);
        assert!(
            diagnostic_kinds(dirty).contains(&"\"implementation-chosen-value\"".to_owned()),
            "{dirty:?}"
        );
        let clean = found
            .first_clean_reach
            .as_ref()
            .unwrap_or_else(|| panic!("{modality:?}: no clean reach: {found:?}"));
        assert_eq!(clean.depth, 2);
        assert!(clean.diagnostics.is_empty(), "{clean:?}");
        assert_eq!(clean.state, dirty.state);
        // The state set matches `mark(5)`, `e(5)`, the end and `f(5)`, and merges the clean
        // arrival at the end, so its clean reach comes through the merge alone; the path set
        // matches that arrival itself.
        let expected = match modality {
            ResultModalityOutput::StateSet => 4,
            ResultModalityOutput::PathSet => 5,
        };
        assert_eq!(found.matched, expected, "{modality:?}: {found:?}");
    }
}

/// A state whose verdict rests on a value the definition leaves to the implementation is
/// refuted in execution mode alone, and undecided under proof agreement, never refuted: the end
/// of `go(5)` against a `requires` that reads the tie `Float2Int(2.5)` (`open_requires`).
#[test]
fn a_verdict_only_execution_mode_gives_is_undecided_under_proof_agreement() {
    let mut backend = backend();
    let execution_only = backend
        .execute_kore(matching(
            ("go", 5),
            ResultModalityOutput::StateSet,
            &open_requires(),
            false,
        ))
        .unwrap();
    let found = matches(&execution_only);
    assert_eq!((found.matched, found.refuted), (4, 4), "{found:?}");
    let agreed = backend
        .execute_kore(matching(
            ("go", 5),
            ResultModalityOutput::StateSet,
            &open_requires(),
            true,
        ))
        .unwrap();
    let found = matches(&agreed);
    let undecided = found
        .undecided
        .iter()
        .find(|entry| entry.reason == UndecidedMatchReasonOutput::UndecidedMatch)
        .unwrap_or_else(|| panic!("no undecided match: {found:?}"));
    assert_eq!(undecided.first.depth, 2);
    assert_eq!(found.refuted + undecided.count, found.matched);
    assert!(found.first_clean_reach.is_none() && found.first_dirty_reach.is_none());
}

/// The configuration an undefined step is taken from is matched when it is reached, decided:
/// `undef(0)`'s only step divides by zero, its leaf is `trivial`, and its initial configuration
/// reaches a pattern of itself at depth 0. The undefined leaf itself is not matched.
#[test]
fn the_configuration_of_an_undefined_step_is_matched_decided() {
    let mut backend = backend();
    for modality in MODALITIES {
        let result = backend
            .execute_kore(matching(
                ("undef", 0),
                modality,
                &head("undef", 0, true),
                false,
            ))
            .unwrap();
        assert_eq!(result.leaves.len(), 1);
        assert_eq!(
            serde_json::to_value(result.leaves[0].reason).unwrap(),
            "trivial"
        );
        let found = matches(&result);
        let reach = found.first_clean_reach.as_ref().expect("a clean reach");
        assert_eq!(reach.depth, 0);
        assert_eq!(found.matched, 1);
    }
}

/// `committed` holds the rules whose successor the run committed to: on `pick(0)` `bad`'s
/// successor divides by zero and is rolled back, so `bad` is in `applied` and not in
/// `committed`; on `go(5)` under `state-set` the `cd` successor is merged into the `bd` one, and
/// `cd` is committed. Without `collect_committed` there is no list, and asking without
/// `collect_coverage` is refused.
#[test]
fn committed_leaves_out_rolled_back_candidates_and_keeps_merged_ones() {
    let mut backend = backend();
    let catalog: Vec<(String, String)> = backend
        .rule_catalog(None)
        .unwrap()
        .into_iter()
        .filter_map(|rule| rule.label.map(|label| (label, rule.id)))
        .collect();
    let id = |label: &str| {
        catalog
            .iter()
            .find(|(name, _)| *name == format!("MATCH.{label}"))
            .unwrap_or_else(|| panic!("no rule {label}"))
            .1
            .clone()
    };
    let coverage = |backend: &mut Backend, program, modality| {
        backend
            .execute_kore(ExecuteRequest {
                collect_coverage: true,
                collect_committed: true,
                ..request(program, modality)
            })
            .unwrap()
            .coverage
            .unwrap()
    };
    for modality in MODALITIES {
        let picked = coverage(&mut backend, ("pick", 0), modality);
        let committed = picked.committed.as_ref().unwrap();
        assert!(picked.applied.contains(&id("bad")), "{picked:?}");
        assert!(!committed.contains(&id("bad")), "{picked:?}");
        assert!(committed.contains(&id("good")), "{picked:?}");
        assert!(committed.iter().all(|entry| picked.applied.contains(entry)));
        let went = coverage(&mut backend, ("go", 5), modality);
        for label in ["ab", "ac", "bd", "cd"] {
            assert!(
                went.committed.as_ref().unwrap().contains(&id(label)),
                "{modality:?} {label}: {went:?}"
            );
        }
    }
    let plain = backend
        .execute_kore(ExecuteRequest {
            collect_coverage: true,
            ..request(("go", 5), ResultModalityOutput::StateSet)
        })
        .unwrap();
    assert!(plain.coverage.unwrap().committed.is_none());
    let refused = backend
        .execute_kore(ExecuteRequest {
            collect_committed: true,
            ..request(("go", 5), ResultModalityOutput::StateSet)
        })
        .unwrap_err();
    assert!(
        refused
            .to_string()
            .contains("collectCommitted requires collectCoverage")
    );
}

/// The wire spellings: `matchStates` with `proofAgreement`, and `collectCommitted`, are read,
/// and the result writes `stateMatches` and `coverage.committed`.
#[test]
fn the_wire_spells_the_options_in_camel_case() {
    let state = json::to_string(&parse_pattern(&initial(("go", 5))).unwrap()).unwrap();
    let pattern = json::to_string(&parse_pattern(&done(5)).unwrap()).unwrap();
    let text = format!(
        r#"{{"state":{state},"collectCoverage":true,"collectCommitted":true,"matchStates":{{"pattern":{pattern},"proofAgreement":true}}}}"#
    );
    let request: ExecuteRequest = serde_json::from_str(&text).unwrap();
    assert!(request.collect_committed);
    assert!(request.match_states.as_ref().unwrap().proof_agreement);
    let output: serde_json::Value =
        serde_json::from_str(&backend().execute_json(request).unwrap()).unwrap();
    assert_eq!(output["stateMatches"]["firstCleanReach"]["depth"], 2);
    assert_eq!(output["stateMatches"]["matched"], 3);
    assert!(output["coverage"]["committed"].is_array());
}

fn windows_request(
    program: (&str, i64),
    modality: ResultModalityOutput,
    length: usize,
) -> ExecuteRequest {
    ExecuteRequest {
        collect_coverage: true,
        collect_committed: true,
        collect_windows: std::num::NonZeroUsize::new(length),
        ..request(program, modality)
    }
}

/// The windows a run reports agree across the modalities, though the `state-set` run merges the
/// second arrival of each diamond: a merged arrival takes the windows that go on into the
/// recorded state's subtree. Their windows of length 1 are `committed`, so a rolled-back
/// candidate (`bad` on `pick(0)`) is in none.
#[test]
fn rule_windows_agree_across_modalities_and_hold_committed_steps_only() {
    let mut backend = backend();
    let catalog: Vec<(String, String)> = backend
        .rule_catalog(None)
        .unwrap()
        .into_iter()
        .filter_map(|rule| rule.label.map(|label| (label, rule.id)))
        .collect();
    let id = |label: &str| {
        catalog
            .iter()
            .find(|(name, _)| *name == format!("MATCH.{label}"))
            .unwrap_or_else(|| panic!("no rule {label}"))
            .1
            .clone()
    };
    for program in PROGRAMS {
        for length in [1, 2, 3] {
            let mut reported = Vec::new();
            for modality in MODALITIES {
                let coverage = backend
                    .execute_kore(windows_request(program, modality, length))
                    .unwrap()
                    .coverage
                    .unwrap();
                let windows = coverage.windows.clone().unwrap();
                assert!(
                    windows
                        .iter()
                        .all(|window| (1..=length).contains(&window.len()))
                );
                assert!(
                    windows.windows(2).all(|pair| pair[0] < pair[1]),
                    "sorted, distinct"
                );
                let singles: Vec<String> = windows
                    .iter()
                    .filter(|window| window.len() == 1)
                    .map(|window| window[0].clone())
                    .collect();
                assert_eq!(&singles, coverage.committed.as_ref().unwrap());
                reported.push(windows);
            }
            assert_eq!(reported[0], reported[1], "{program:?} length {length}");
        }
    }
    let went = backend
        .execute_kore(windows_request(
            ("go", 5),
            ResultModalityOutput::StateSet,
            2,
        ))
        .unwrap();
    let windows = went.coverage.unwrap().windows.unwrap();
    assert!(windows.contains(&vec![id("ab"), id("bd")]), "{windows:?}");
    assert!(windows.contains(&vec![id("ac"), id("cd")]), "{windows:?}");
    let picked = backend
        .execute_kore(windows_request(
            ("pick", 0),
            ResultModalityOutput::StateSet,
            3,
        ))
        .unwrap();
    let windows = picked.coverage.unwrap().windows.unwrap();
    assert!(
        windows.iter().all(|window| !window.contains(&id("bad"))),
        "{windows:?}"
    );
    assert!(windows.contains(&vec![id("good")]), "{windows:?}");
}

/// Asking for windows changes no other field of the result; without it the coverage has no
/// `windows` key, and without `collectCoverage` the request is refused.
#[test]
fn rule_windows_change_no_other_field() {
    let mut backend = backend();
    for program in PROGRAMS {
        for modality in MODALITIES {
            for max_work in [None, Some(3)] {
                let plain = ExecuteRequest {
                    collect_coverage: true,
                    max_work,
                    ..request(program, modality)
                };
                let without: serde_json::Value =
                    serde_json::from_str(&backend.execute_json(plain.clone()).unwrap()).unwrap();
                assert!(without["coverage"].get("windows").is_none());
                for length in [1, 3] {
                    let with = ExecuteRequest {
                        collect_windows: std::num::NonZeroUsize::new(length),
                        ..plain.clone()
                    };
                    let mut with: serde_json::Value =
                        serde_json::from_str(&backend.execute_json(with).unwrap()).unwrap();
                    assert!(with["coverage"]["windows"].is_array());
                    with["coverage"].as_object_mut().unwrap().remove("windows");
                    assert_eq!(with, without, "{program:?} {modality:?} {max_work:?}");
                }
            }
        }
    }
    let refused = backend
        .execute_kore(ExecuteRequest {
            collect_windows: std::num::NonZeroUsize::new(2),
            ..request(("go", 5), ResultModalityOutput::StateSet)
        })
        .unwrap_err();
    assert!(
        refused
            .to_string()
            .contains("collectWindows requires collectCoverage")
    );
}

/// The wire spelling `collectWindows` is read as a positive length, and the result writes
/// `coverage.windows`, a list of lists of rule ids; a length of 0 is no request.
#[test]
fn the_wire_spells_collect_windows_in_camel_case() {
    let state = json::to_string(&parse_pattern(&initial(("go", 5))).unwrap()).unwrap();
    let text = |length: u64| {
        format!(r#"{{"state":{state},"collectCoverage":true,"collectWindows":{length}}}"#)
    };
    let request: ExecuteRequest = serde_json::from_str(&text(2)).unwrap();
    assert_eq!(request.collect_windows, std::num::NonZeroUsize::new(2));
    let output: serde_json::Value =
        serde_json::from_str(&backend().execute_json(request).unwrap()).unwrap();
    let windows = output["coverage"]["windows"].as_array().unwrap();
    assert!(
        windows
            .iter()
            .any(|window| window.as_array().unwrap().len() == 2)
    );
    assert!(windows.iter().all(|window| {
        window
            .as_array()
            .unwrap()
            .iter()
            .all(serde_json::Value::is_string)
    }));
    assert!(serde_json::from_str::<ExecuteRequest>(&text(0)).is_err());
}

const BUS_SOURCE: &str = include_str!("../fixtures/state-matches/bus.k");

/// The KORE of `BUS_SOURCE`, compiled once per process.
fn bus_definition_kore() -> std::sync::Arc<String> {
    static KORE: shared::Shared<String> = shared::Shared::new();
    KORE.get(|| {
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = load_with_options(
            ResolvedSource::new("bus.k", BUS_SOURCE),
            "BUS",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust.excluded_module_attribute().into(),
                ],
                ..LoadOptions::default()
            },
        )
        .unwrap();
        compile_loaded_definition(&loaded, CompileOptions::default())
            .unwrap()
            .definition_kore
    })
}

fn bus_backend() -> Backend {
    Backend::new(&bus_definition_kore(), "BUS", BackendOptions::DEFAULT).unwrap()
}

/// The initial configuration of `log(value)`.
fn bus_initial(value: i64) -> String {
    format!(
        "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortPgm{{}}, SortKItem{{}}}}(Lbllog{{}}({})), dotk{{}}())), Lbl'-LT-'bus'-GT-'{{}}(Lbl'Stop'List{{}}()), Lbl'-LT-'generatedCounter'-GT-'{{}}({}))",
        int(value),
        int(0)
    )
}

/// A configuration pattern with `bus` in `<bus>`, any `<k>` and counter, and `requires` (a Bool
/// term) when given.
fn bus_pattern(bus: &str, requires: Option<&str>) -> String {
    let term = format!(
        "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}(VarK:SortK{{}}), Lbl'-LT-'bus'-GT-'{{}}({bus}), VarGC:SortGeneratedCounterCell{{}})"
    );
    match requires {
        None => term,
        Some(requires) => format!(
            "\\and{{SortGeneratedTopCell{{}}}}({term}, \\equals{{SortBool{{}}, SortGeneratedTopCell{{}}}}({requires}, \\dv{{SortBool{{}}}}(\"true\")))"
        ),
    }
}

/// `left right` of `List`.
fn list_concat(left: &str, right: &str) -> String {
    format!("Lbl'Unds'List'Unds'{{}}({left}, {right})")
}

fn list_item(element: &str) -> String {
    format!("LblListItem{{}}({element})")
}

/// The patterns of the bus fixture, each with whether some state of `log(7)` matches it:
/// `L1 ListItem(write(49424, V)) L2` (an item between two list parts), the same with address 5
/// (no state), and `L1 ListItem(write(A1, V1)) L2 ListItem(read(A2, V2)) L3 requires
/// V1 ==Int V2` (two ordered items linked by a condition), which holds after the read, and its
/// order reversed, which no state holds.
fn bus_patterns() -> Vec<(&'static str, String, bool)> {
    let between = |address: i64| {
        bus_pattern(
            &list_concat(
                "VarL1:SortList{}",
                &list_concat(
                    &list_item(&format!("Lblwrite{{}}({}, VarV:SortInt{{}})", int(address))),
                    "VarL2:SortList{}",
                ),
            ),
            None,
        )
    };
    let ordered = |first: &str, second: &str| {
        bus_pattern(
            &list_concat(
                "VarL1:SortList{}",
                &list_concat(
                    &list_item(&format!(
                        "Lbl{first}{{}}(VarA1:SortInt{{}}, VarV1:SortInt{{}})"
                    )),
                    &list_concat(
                        "VarL2:SortList{}",
                        &list_concat(
                            &list_item(&format!(
                                "Lbl{second}{{}}(VarA2:SortInt{{}}, VarV2:SortInt{{}})"
                            )),
                            "VarL3:SortList{}",
                        ),
                    ),
                ),
            ),
            Some("Lbl'UndsEqlsEqls'Int'Unds'{}(VarV1:SortInt{}, VarV2:SortInt{})"),
        )
    };
    vec![
        ("between", between(49424), true),
        ("between-absent", between(5), false),
        ("write-then-read", ordered("write", "read"), true),
        ("read-then-write", ordered("read", "write"), false),
    ]
}

/// FB55-LIST-SCAN, the search route: `search_pattern_kore` decides a pattern with an item
/// between two list parts, or with two ordered items, on the closed `<bus>` lists of `log(7)`:
/// a match with empty constraints where one holds, and a complete search without a match where
/// none does.
#[test]
fn a_search_decides_list_items_between_list_parts() {
    let mut backend = bus_backend();
    for (name, pattern, reached) in bus_patterns() {
        let search = backend
            .search_pattern_kore(SearchPatternRequest {
                search_type: SearchTypeArg::All,
                max_depth: Some(50),
                ..SearchPatternRequest::new(
                    parse_pattern(&bus_initial(7)).unwrap(),
                    parse_pattern(&pattern).unwrap(),
                )
            })
            .unwrap();
        assert!(search.incomplete.is_empty(), "{name}: {search:?}");
        assert!(
            search
                .matches
                .iter()
                .all(|found| found.constraints.is_empty()),
            "{name}: {search:?}"
        );
        assert_eq!(!search.matches.is_empty(), reached, "{name}: {search:?}");
    }
}

/// FB55-LIST-SCAN, the state-matcher route: an execute request's `match_states` decides the same
/// patterns on the same states, with proof agreement: a clean reach where one holds, every state
/// refuted where none does, no state undecided.
#[test]
fn state_matches_decide_list_items_between_list_parts() {
    let mut backend = bus_backend();
    for (name, pattern, reached) in bus_patterns() {
        for modality in MODALITIES {
            let result = backend
                .execute_kore(ExecuteRequest {
                    result_modality: modality,
                    max_depth: Some(50),
                    match_states: Some(StateMatchRequest {
                        pattern: parse_pattern(&pattern).unwrap(),
                        proof_agreement: true,
                        chain: None,
                    }),
                    ..ExecuteRequest::new(parse_pattern(&bus_initial(7)).unwrap())
                })
                .unwrap();
            let found = matches(&result);
            assert!(found.undecided.is_empty(), "{name} {modality:?}: {found:?}");
            assert_eq!(
                found.first_clean_reach.is_some(),
                reached,
                "{name} {modality:?}: {found:?}"
            );
            if !reached {
                assert_eq!(
                    found.refuted, found.matched,
                    "{name} {modality:?}: {found:?}"
                );
            }
        }
    }
}

const CHAIN_SOURCE: &str = include_str!("../fixtures/state-matches/chain.k");

/// The KORE of `CHAIN_SOURCE`, compiled once per process.
fn chain_definition_kore() -> std::sync::Arc<String> {
    static KORE: shared::Shared<String> = shared::Shared::new();
    KORE.get(|| {
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = load_with_options(
            ResolvedSource::new("chain.k", CHAIN_SOURCE),
            "CHAIN",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust.excluded_module_attribute().into(),
                ],
                ..LoadOptions::default()
            },
        )
        .unwrap();
        compile_loaded_definition(&loaded, CompileOptions::default())
            .unwrap()
            .definition_kore
    })
}

fn chain_backend() -> Backend {
    Backend::new(&chain_definition_kore(), "CHAIN", BackendOptions::DEFAULT).unwrap()
}

/// `<k> head(VarP) ~> _ </k>` with any `<out>`.
fn head_p(head: &str, pgm: bool) -> String {
    let item = format!("Lbl{head}{{}}(VarP:SortInt{{}})");
    let item = if pgm {
        format!("inj{{SortPgm{{}}, SortKItem{{}}}}({item})")
    } else {
        item
    };
    top(
        &format!("kseq{{}}({item}, VarREST:SortK{{}})"),
        "VarO:SortInt{}",
    )
}

/// `<k> .K </k> <out> P </out>`.
fn done_p() -> String {
    top("dotk{}()", "VarP:SortInt{}")
}

fn variable_p() -> k_rust::kore::ast::Variable {
    match &parse_pattern("VarP:SortInt{}").unwrap() {
        Pattern::Variable(variable) => variable.clone(),
        _ => unreachable!("a variable parses as one"),
    }
}

/// A step `pattern` that imports `P` when `imports` and exports it when `exports`.
fn chain_step(pattern: &str, imports: bool, exports: bool) -> ChainStepRequest {
    ChainStepRequest {
        pattern: parse_pattern(pattern).unwrap(),
        imports: if imports {
            vec![variable_p()]
        } else {
            Vec::new()
        },
        exports: if exports {
            vec![variable_p()]
        } else {
            Vec::new()
        },
        unless: None,
    }
}

/// A request matching the chain `steps` on `program`, with the first step as the state-match
/// pattern.
fn chained(
    program: (&str, i64),
    modality: ResultModalityOutput,
    steps: Vec<ChainStepRequest>,
) -> ExecuteRequest {
    ExecuteRequest {
        match_states: Some(StateMatchRequest {
            pattern: steps[0].pattern.clone(),
            proof_agreement: false,
            chain: Some(ChainRequest {
                steps,
                partial_cap: 256,
            }),
        }),
        ..request(program, modality)
    }
}

fn chain_matches(result: &KoreExecutionResult) -> &ChainMatchesOutput<Pattern> {
    matches(result)
        .chain
        .as_ref()
        .expect("the request matched a chain")
}

fn depths(completion: Option<&ChainCompletionOutput<Pattern>>) -> Option<Vec<u64>> {
    completion.map(|completion| completion.steps.iter().map(|step| step.depth).collect())
}

/// A chain holds along one path: on `go(5)` the `b` and `c` states are on different branches,
/// so `b(P)` then `c(P)` never completes, and the decided "no" leaves nothing undecided or
/// evicted; `b(P)` then the end with `<out> P </out>` completes on the `b` branch, with the
/// step's bindings.
#[test]
fn a_chain_holds_only_along_one_path() {
    let mut backend = chain_backend();
    for modality in MODALITIES {
        let result = backend
            .execute_kore(chained(
                ("go", 5),
                modality,
                vec![
                    chain_step(&head_p("b", false), false, true),
                    chain_step(&head_p("c", false), true, false),
                ],
            ))
            .unwrap();
        let found = chain_matches(&result);
        assert!(
            found.first_clean_completion.is_none(),
            "{modality:?}: {found:?}"
        );
        assert!(
            found.first_dirty_completion.is_none(),
            "{modality:?}: {found:?}"
        );
        assert!(found.undecided.is_empty(), "{modality:?}: {found:?}");
        assert_eq!(found.overflowed_paths, 0);
        assert_eq!(found.peak_partials, 1);

        let result = backend
            .execute_kore(chained(
                ("go", 5),
                modality,
                vec![
                    chain_step(&head_p("b", false), false, true),
                    chain_step(&done_p(), true, false),
                ],
            ))
            .unwrap();
        let found = chain_matches(&result);
        let completion = found.first_clean_completion.as_ref();
        assert_eq!(
            depths(completion),
            Some(vec![1, 5]),
            "{modality:?}: {found:?}"
        );
        let completion = completion.unwrap();
        assert_eq!(
            completion
                .steps
                .iter()
                .map(|step| step.step)
                .collect::<Vec<_>>(),
            [1, 2]
        );
        let bound = |step: usize| {
            completion.steps[step]
                .bindings
                .iter()
                .map(|binding| binding.variable.to_string())
                .collect::<Vec<_>>()
        };
        assert!(
            bound(0).iter().any(|name| name.contains("VarP")),
            "{completion:?}"
        );
        assert!(
            !bound(1).iter().any(|name| name.contains("VarP")),
            "{completion:?}"
        );
    }
}

/// Under `state-set` an arrival is merged only into a recorded state its chain progress agrees
/// with. On `go(5)` the `c` branch reaches `t(2)` equal to the `b` branch's: a chain that needs
/// the `c` state completes only because that merge is refused, and the run expands the `c`
/// branch's tail, so its `work` exceeds the run's without the chain; a chain whose progress is
/// the same on both branches keeps the merge and the run's `work`.
#[test]
fn a_merge_is_refused_for_unequal_progress() {
    let mut backend = chain_backend();
    let plain = backend
        .execute_kore(request(("go", 5), ResultModalityOutput::StateSet))
        .unwrap();
    let single = backend
        .execute_kore(matching(
            ("go", 5),
            ResultModalityOutput::StateSet,
            &head_p("c", false),
            false,
        ))
        .unwrap();
    assert_eq!(single.work, plain.work);

    let refused = backend
        .execute_kore(chained(
            ("go", 5),
            ResultModalityOutput::StateSet,
            vec![
                chain_step(&head_p("c", false), false, true),
                chain_step(&done_p(), true, false),
            ],
        ))
        .unwrap();
    let found = chain_matches(&refused);
    assert_eq!(
        depths(found.first_clean_completion.as_ref()),
        Some(vec![1, 5]),
        "{found:?}"
    );
    assert!(refused.work > plain.work, "{} {}", refused.work, plain.work);
    assert_eq!(refused.leaves.len(), plain.leaves.len());

    let kept = backend
        .execute_kore(chained(
            ("go", 5),
            ResultModalityOutput::StateSet,
            vec![
                chain_step(&head_p("go", true), false, true),
                chain_step(&done_p(), true, false),
            ],
        ))
        .unwrap();
    assert_eq!(
        depths(chain_matches(&kept).first_clean_completion.as_ref()),
        Some(vec![0, 5])
    );
    assert_eq!(kept.work, plain.work);
}

/// An arrival on a clean path is not merged into a recorded state on a path that is not clean,
/// even with equal progress: on `mark(5)` the step from `e(5)`, met first, reads an
/// implementation-chosen value, and the `f(5)` branch reaches the same end cleanly, so the chain
/// from `mark(P)` to the end has a dirty completion and a clean one in both modalities.
#[test]
fn a_clean_arrival_is_not_merged_into_a_dirty_one() {
    let mut backend = chain_backend();
    for modality in MODALITIES {
        let result = backend
            .execute_kore(chained(
                ("mark", 5),
                modality,
                vec![
                    chain_step(&head_p("mark", true), false, true),
                    chain_step(&done_p(), true, false),
                ],
            ))
            .unwrap();
        let found = chain_matches(&result);
        let dirty = found
            .first_dirty_completion
            .as_ref()
            .expect("a dirty completion");
        assert_eq!(depths(Some(dirty)), Some(vec![0, 2]));
        assert_eq!(
            depths(found.first_clean_completion.as_ref()),
            Some(vec![0, 2]),
            "{modality:?}: {found:?}"
        );
        assert!(
            found
                .first_clean_completion
                .as_ref()
                .unwrap()
                .diagnostics
                .is_empty()
        );
        assert_eq!(found.dirty_completions, 1);
    }
}

/// A stop ends the paths a chain is matched on: with the terminal rule `down`, the path of
/// `loop(3)` ends at `loop(2)`, which is matched, so `loop(3)` then `loop(2)` completes and
/// `loop(3)` then `loop(1)` does not; without the stop both complete.
#[test]
fn a_stop_ends_the_paths_a_chain_is_matched_on() {
    let mut backend = chain_backend();
    for (stopped, last, completes) in [(true, 2, true), (true, 1, false), (false, 1, true)] {
        for modality in MODALITIES {
            let mut request = chained(
                ("loop", 3),
                modality,
                vec![
                    chain_step(&head("loop", 3, true), false, false),
                    chain_step(&head("loop", last, true), false, false),
                ],
            );
            if stopped {
                request.terminal_rules = vec!["CHAIN.down".to_owned()];
            }
            let result = backend.execute_kore(request).unwrap();
            let found = chain_matches(&result);
            assert_eq!(
                depths(found.first_clean_completion.as_ref()),
                completes.then(|| vec![0, u64::try_from(3 - last).unwrap()]),
                "stopped {stopped} last {last} {modality:?}: {found:?}"
            );
        }
    }
}

/// Refusing a merge for unequal progress spends work the counted budget bounds: a budget the
/// run without a chain completes within cuts the run that refuses the merge, with a `work-bound`
/// leaf, before the chain completes.
#[test]
fn a_refused_merge_spends_work_the_budget_counts() {
    let mut backend = chain_backend();
    let plain = backend
        .execute_kore(request(("go", 5), ResultModalityOutput::StateSet))
        .unwrap();
    let bounded = |request: ExecuteRequest| ExecuteRequest {
        max_work: Some(plain.work),
        ..request
    };
    let within: serde_json::Value = serde_json::from_str(
        &backend
            .execute_json(bounded(request(("go", 5), ResultModalityOutput::StateSet)))
            .unwrap(),
    )
    .unwrap();
    assert!(!within.to_string().contains("work-bound"), "{within}");
    let cut = bounded(chained(
        ("go", 5),
        ResultModalityOutput::StateSet,
        vec![
            chain_step(&head_p("c", false), false, true),
            chain_step(&done_p(), true, false),
        ],
    ));
    let cut: serde_json::Value = serde_json::from_str(&backend.execute_json(cut).unwrap()).unwrap();
    assert!(cut.to_string().contains("work-bound"), "{cut}");
    assert!(
        cut["stateMatches"]["chain"]
            .get("firstCleanCompletion")
            .is_none(),
        "{cut}"
    );
}

/// The wire spells a chain in camel case, with each variable a KORE JSON envelope, and the
/// result reports it under `stateMatches.chain` with steps numbered from 1; a request without a
/// chain reports none. A chain whose imports are not exported by an earlier step is refused.
#[test]
fn the_wire_spells_a_chain_in_camel_case() {
    let kore = |source: &str| json::to_string(&parse_pattern(source).unwrap()).unwrap();
    let state = kore(&initial(("go", 5)));
    let first = kore(&head_p("b", false));
    let second = kore(&done_p());
    let p = kore("VarP:SortInt{}");
    let text = |imports: &str| {
        format!(
            r#"{{"state":{state},"matchStates":{{"pattern":{first},"chain":{{"partialCap":4,"steps":[{{"pattern":{first},"exports":[{p}]}},{{"pattern":{second},"imports":{imports}}}]}}}}}}"#
        )
    };
    let request: ExecuteRequest = serde_json::from_str(&text(&format!("[{p}]"))).unwrap();
    let chain = request
        .match_states
        .as_ref()
        .unwrap()
        .chain
        .as_ref()
        .unwrap();
    assert_eq!(chain.partial_cap, 4);
    assert_eq!(chain.steps[1].imports, [variable_p()]);
    let mut backend = chain_backend();
    let output: serde_json::Value =
        serde_json::from_str(&backend.execute_json(request).unwrap()).unwrap();
    let chain = &output["stateMatches"]["chain"];
    assert_eq!(
        chain["firstCleanCompletion"]["steps"][1]["step"], 2,
        "{chain}"
    );
    assert_eq!(
        chain["firstCleanCompletion"]["steps"][1]["depth"], 5,
        "{chain}"
    );
    assert_eq!(chain["peakPartials"], 1, "{chain}");
    assert!(chain["states"].as_u64().unwrap() > 0);

    let refused: ExecuteRequest = serde_json::from_str(&text("[]")).unwrap();
    let error = backend.execute_json(refused).unwrap_err();
    assert!(
        error.to_string().contains("invalid matchStates.chain"),
        "{error}"
    );
    let not_a_variable = text(&format!("[{}]", kore(&int(1))));
    assert!(serde_json::from_str::<ExecuteRequest>(&not_a_variable).is_err());

    let single: serde_json::Value = serde_json::from_str(
        &backend
            .execute_json(matching(
                ("go", 5),
                ResultModalityOutput::StateSet,
                &done(5),
                false,
            ))
            .unwrap(),
    )
    .unwrap();
    assert!(single["stateMatches"].is_object());
    assert!(single["stateMatches"].get("chain").is_none(), "{single}");
}

/// A SET-hooked sort other than the library's Set, whose element is declared at `Int`: a set
/// pattern's frame beside an element takes the subject's other elements only under the reading
/// `hook-carries` of hook-at-declared-sort (under `dedup` it may hold the matched element
/// again). `start` takes `startI(S)` to `holdI(S, Float2Int(2.5))`, reading an
/// implementation-chosen value (the tie `Float2Int(2.5)`, class `float-rounding`: 2 and 3 are
/// both nearest, and the definition names no tie rule), and `hold` takes `holdI(S, N)` to
/// `dropI(S)` whatever `N` is. (Moved: `start` read `lengthString(Base2String(255, 16))`, whose
/// letter case is now the decided reading base2string-letter-case, recorded and no mark.)
const ISET_DEFINITION: &str = r#"[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  hooked-symbol float2int{}(SortFloat{}) : SortInt{}
    [function{}(), total{}(), hook{}("FLOAT.float2int")]
  hooked-sort SortISet{}
    [hook{}("SET.Set"), unit{}(isetUnit{}()), element{}(isetItem{}()), concat{}(isetConcat{}())]
  hooked-symbol isetUnit{}() : SortISet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol isetItem{}(SortInt{}) : SortISet{} [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol isetConcat{}(SortISet{}, SortISet{}) : SortISet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  sort SortC{} []
  symbol dropI{}(SortISet{}) : SortC{} [constructor{}()]
  symbol builtI{}(SortISet{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(dropI{}(isetConcat{}(isetItem{}(X:SortInt{}), R:SortISet{})), \top{SortC{}}()),
    builtI{}(R:SortISet{})) [label{}("drop-i")]
  symbol startI{}(SortISet{}) : SortC{} [constructor{}()]
  symbol holdI{}(SortISet{}, SortInt{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(startI{}(S:SortISet{}), \top{SortC{}}()),
    holdI{}(S:SortISet{}, float2int{}(\dv{SortFloat{}}("2.5")))) [label{}("start")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(holdI{}(S:SortISet{}, N:SortInt{}), \top{SortC{}}()),
    dropI{}(S:SortISet{})) [label{}("hold")]
endmodule []"#;

/// The state match follows the run's reading mode, and reports its readings on the verdict,
/// never on the run: `matchStates` with the pattern `dropI({X} R)` over `dropI({1, 2})` at
/// depth zero, where the run takes no step. In default mode the verdict is a clean reach whose
/// `readings` list `hook-carries`; in strict mode the match withholds, and the state is
/// undecided. In both, the result without `stateMatches` is the result of the request without
/// `matchStates`.
///
/// The run's own leaf: `isetItem` has no F1 sentence, so the start's set value rests on
/// hook-carries (kk:t207); a default run shows the start defined under it and its leaf lists
/// `hook-carries`, and a strict leaf lists no reading. Moved: the default leaf listed no reading
/// (cause: krust-deferdef, 4b370589fb, DEFERDEF-6 c5dfe9c421 "a set's value claim at a SET.Set
/// sort without its element symbol's F1 rests on hook-carries"; applied ruling a8 Q50,
/// 2026-12-04).
#[test]
fn a_state_match_reads_in_the_run_s_mode_and_lists_its_readings_on_the_verdict() {
    let mut backend = Backend::new(ISET_DEFINITION, "MAIN", BackendOptions::DEFAULT).unwrap();
    let initial = format!(
        "dropI{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})))",
        int(1),
        int(2)
    );
    let target = "dropI{}(isetConcat{}(isetItem{}(X:SortInt{}), R:SortISet{}))";
    let carries =
        serde_json::json!([{"parameter": "hook-at-declared-sort", "reading": "hook-carries"}]);
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let plain = ExecuteRequest {
            max_depth: Some(0),
            reading_mode: mode,
            ..ExecuteRequest::new(parse_pattern(&initial).unwrap())
        };
        let without: serde_json::Value =
            serde_json::from_str(&backend.execute_json(plain.clone()).unwrap()).unwrap();
        let with = ExecuteRequest {
            match_states: Some(StateMatchRequest::new(parse_pattern(target).unwrap())),
            ..plain
        };
        let mut with: serde_json::Value =
            serde_json::from_str(&backend.execute_json(with).unwrap()).unwrap();
        let found = with
            .as_object_mut()
            .unwrap()
            .remove("stateMatches")
            .expect("the request matched states");
        assert_eq!(with, without, "{mode:?}");
        assert_eq!(without["leaves"].as_array().unwrap().len(), 1, "{without}");
        assert_start_leaf_readings(&without, mode);
        assert_eq!(found["matched"], 1, "{found}");
        match mode {
            ReadingModeArg::Default => {
                assert_eq!(found["firstCleanReach"]["readings"], carries, "{found}");
                assert!(found.get("undecided").is_none(), "{found}");
            }
            ReadingModeArg::Strict => {
                assert!(found.get("firstCleanReach").is_none(), "{found}");
                assert_eq!(
                    found["undecided"][0]["reason"], "undecided-match",
                    "{found}"
                );
                assert!(
                    found["undecided"][0]["first"].get("readings").is_none(),
                    "{found}"
                );
            }
        }
    }
}

/// The readings of the one leaf of a depth-zero run from an `ISET_DEFINITION` start: a default
/// leaf lists `hook-carries`, under which the run shows the start defined; a strict leaf lists
/// none.
fn assert_start_leaf_readings(result: &serde_json::Value, mode: ReadingModeArg) {
    let readings = result["leaves"][0].get("readings");
    match mode {
        ReadingModeArg::Default => assert_eq!(
            readings,
            Some(&serde_json::json!([
                {"parameter": "hook-at-declared-sort", "reading": "hook-carries"}
            ])),
            "{result}"
        ),
        ReadingModeArg::Strict => assert!(readings.is_none(), "{result}"),
    }
}

/// A refutation lists on the wire the readings it rests on, and is not made in strict mode:
/// `matchStates` over `dropI({1, 2})` at depth zero, where only the match reads. With the
/// pattern `dropI({3} R)` no element of the state is `3`, but an instance whose `R` holds `3`
/// concatenates two sets with an element in common, whose value the reading `rest` of
/// hook-at-declared-sort leaves to the interpretation, possibly the state's set. So in default
/// mode the match refutes the state under `hook-carries`, and `countReadings` lists it under
/// `refuted` and `matched`, with no `dirtyReaches` key; in strict mode the match takes no reading and the state
/// is `undecided-match`, with no `refuted` count and no `countReadings`. The contrast: the
/// pattern `builtI(R)` clashes with the state's constructor. In every case the result without
/// `stateMatches` is the result of the request without `matchStates`.
///
/// `dropI` and `builtI` are declared `constructor{}()` alone; two free constructors are apart,
/// and one is injective, under every reading of kk:t396-ctor-attribute-alone, so neither
/// refutation rests on a t396 reading: the frame lists `hook-carries` alone, and the clash
/// refutes in both modes with no `countReadings`. Moved, as this test foretold: both
/// refutations listed `constructors-unless-equated` and the strict clash was `undecided-match`
/// (cause: krust-t396unify, dcbdaaebed, T396UNIFY-4 96df382aa5). The run's own leaf lists
/// `hook-carries` in default mode ([`assert_start_leaf_readings`]; cause: krust-deferdef,
/// 4b370589fb).
#[test]
fn a_state_match_refutation_lists_its_readings_and_is_undecided_in_strict_mode() {
    let mut backend = Backend::new(ISET_DEFINITION, "MAIN", BackendOptions::DEFAULT).unwrap();
    let initial = format!(
        "dropI{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})))",
        int(1),
        int(2)
    );
    let frame = format!(
        "dropI{{}}(isetConcat{{}}(isetItem{{}}({}), R:SortISet{{}}))",
        int(3)
    );
    let clash = "builtI{}(R:SortISet{})";
    let carries =
        serde_json::json!([{"parameter": "hook-at-declared-sort", "reading": "hook-carries"}]);
    let mut matched = |target: &str, mode: ReadingModeArg| -> serde_json::Value {
        let plain = ExecuteRequest {
            max_depth: Some(0),
            reading_mode: mode,
            ..ExecuteRequest::new(parse_pattern(&initial).unwrap())
        };
        let without: serde_json::Value =
            serde_json::from_str(&backend.execute_json(plain.clone()).unwrap()).unwrap();
        let with = ExecuteRequest {
            match_states: Some(StateMatchRequest::new(parse_pattern(target).unwrap())),
            ..plain
        };
        let mut with: serde_json::Value =
            serde_json::from_str(&backend.execute_json(with).unwrap()).unwrap();
        let found = with
            .as_object_mut()
            .unwrap()
            .remove("stateMatches")
            .expect("the request matched states");
        assert_eq!(with, without, "{target} {mode:?}");
        assert_start_leaf_readings(&without, mode);
        assert_eq!(found["matched"], 1, "{found}");
        found
    };

    let found = matched(&frame, ReadingModeArg::Default);
    assert_eq!(
        (&found["refuted"], &found["countReadings"]),
        (
            &serde_json::json!(1),
            &serde_json::json!({ "refuted": carries, "matched": carries })
        ),
        "{found}"
    );
    assert!(found.get("undecided").is_none(), "{found}");

    let found = matched(&frame, ReadingModeArg::Strict);
    assert_eq!(found["refuted"], 0, "{found}");
    assert!(found.get("countReadings").is_none(), "{found}");
    assert_eq!(
        (
            &found["undecided"][0]["reason"],
            &found["undecided"][0]["count"]
        ),
        (&serde_json::json!("undecided-match"), &serde_json::json!(1)),
        "{found}"
    );
    assert!(
        found["undecided"][0]["first"].get("readings").is_none(),
        "{found}"
    );

    // The clash of two free constructors rests on no reading: it refutes in both modes.
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let found = matched(clash, mode);
        assert_eq!(found["refuted"], 1, "{mode:?}: {found}");
        assert!(found.get("countReadings").is_none(), "{mode:?}: {found}");
        assert!(found.get("undecided").is_none(), "{mode:?}: {found}");
    }
}

/// A dirty reach after the first lists on the wire the readings its match took under
/// `countReadings.dirtyReaches`: a default run of `startI({1, 2, 3})` steps by `start`, which
/// reads an implementation-chosen value (`ISET_DEFINITION`), then by `hold`, then by `drop-i`
/// under `hook-carries` to `builtI` of each pair, three states at depth three on a prefix that
/// is not clean: in another model the chosen value may differ, and with it the path.
/// `hook-carries`, the registry's decided default, is no such thing. The three
/// states before them are refuted by their constructors. With the pattern `builtI({X} R)` each
/// reaches under `hook-carries`, its match's own reading: the first is `firstDirtyReach`,
/// listing it with its path's and naming the chosen value among its diagnostics, and
/// `countReadings` lists it once under `dirtyReaches` and under `matched` (each a count of the
/// two later reaches), with no `refuted` key, since the constructor clashes took none.
/// The contrast: with the pattern `builtI(R)` the states reach taking no reading of their own
/// match, but each reached state's existence rests on `hook-carries` (a8 Q60), listed under
/// `dirtyReaches` and `matched`. And from
/// `dropI({1, 2, 3})`, whose one step is `drop-i`'s, the states at depth one are reached on a
/// clean prefix, `hook-carries` being decided: the first is `firstCleanReach`, listing it,
/// matching stops there, and no reach is dirty. (Moved: these were the test's dirty reaches,
/// from when every reading, a decided one too, left a prefix unclean.) In every case the result
/// without `stateMatches` is the result of the request without `matchStates`.
///
/// Pinned as main stands (e1's option (b), T400-END-14). Each state a match counts is one a rule
/// wrote, so its count reads kk:t400-ctor-functional's `one-value` at the match's count site
/// (ruling a8, 2026-12-02, T400-END): every reach lists it, and the counts list it under
/// `dirtyReaches`, `matched` and `refuted`, so the contrast `builtI(R)` lists `countReadings` too.
/// The constructor clashes (`dropI`, `builtI`, `startI` and `holdI` are declared
/// `constructor{}()` alone) rest on no reading: two free constructors are apart under every
/// reading of kk:t396-ctor-attribute-alone. Moved, as this test foretold: the clashes listed
/// `constructors-unless-equated` under `refuted` and `matched` (cause: krust-t396unify,
/// dcbdaaebed, T396UNIFY-4 96df382aa5).
#[test]
fn a_dirty_reach_after_the_first_lists_its_readings_under_its_count() {
    let mut backend = Backend::new(ISET_DEFINITION, "MAIN", BackendOptions::DEFAULT).unwrap();
    let initial = |head: &str| {
        format!(
            "{head}{{}}(isetConcat{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})), isetItem{{}}({})))",
            int(1),
            int(2),
            int(3)
        )
    };
    let carries =
        serde_json::json!([{"parameter": "hook-at-declared-sort", "reading": "hook-carries"}]);
    let one_value =
        serde_json::json!({"parameter": "constructor-term-value-count", "reading": "one-value"});
    let carries_one = carries[0].clone();
    // A reach's readings: the count's `one-value` beside its path's `hook-carries`.
    let reached = serde_json::json!([one_value, carries_one]);
    let frame = "builtI{}(isetConcat{}(isetItem{}(X:SortInt{}), R:SortISet{}))";
    let mut run = |head: &str, target: &str| -> serde_json::Value {
        let plain = ExecuteRequest::new(parse_pattern(&initial(head)).unwrap());
        let without: serde_json::Value =
            serde_json::from_str(&backend.execute_json(plain.clone()).unwrap()).unwrap();
        let with = ExecuteRequest {
            match_states: Some(StateMatchRequest::new(parse_pattern(target).unwrap())),
            ..plain
        };
        let mut with: serde_json::Value =
            serde_json::from_str(&backend.execute_json(with).unwrap()).unwrap();
        let found = with
            .as_object_mut()
            .unwrap()
            .remove("stateMatches")
            .expect("the request matched states");
        assert_eq!(with, without, "{target}");
        assert_eq!(without["leaves"].as_array().unwrap().len(), 3, "{without}");
        found
    };
    let mut matched = |target: &str| -> serde_json::Value {
        let found = run("startI", target);
        assert_eq!(
            (&found["matched"], &found["refuted"], &found["dirtyReaches"]),
            (
                &serde_json::json!(6),
                &serde_json::json!(3),
                &serde_json::json!(3)
            ),
            "{found}"
        );
        assert!(found.get("firstCleanReach").is_none(), "{found}");
        let first = &found["firstDirtyReach"];
        assert_eq!(first["depth"], 3, "{found}");
        assert_eq!(first["readings"], reached, "{found}");
        assert!(
            first["diagnostics"]
                .as_array()
                .unwrap()
                .iter()
                .any(|diagnostic| diagnostic["kind"] == "implementation-chosen-value"),
            "{found}"
        );
        found
    };

    let found = matched(frame);
    assert_eq!(
        found["countReadings"],
        serde_json::json!({
            "dirtyReaches": [one_value, carries_one],
            "matched": [one_value, carries_one],
            "refuted": [one_value],
        }),
        "{found}"
    );

    // The contrast's reaches take no reading of their own match, but each reached state must be
    // shown to exist, and the existence of its set rests on `hook-carries` (a8 Q60): they list it
    // beside their counts' `one-value`. (Moved: they listed `one-value` alone; cause:
    // krust-deferdef, 4b370589fb, DEFERDEF-8 bfee6a77d0 "a chain's state existence takes the
    // run's readings".)
    let found = matched("builtI{}(R:SortISet{})");
    assert_eq!(
        found["countReadings"],
        serde_json::json!({
            "dirtyReaches": [one_value, carries_one],
            "matched": [one_value, carries_one],
            "refuted": [one_value],
        }),
        "{found}"
    );

    let found = run("dropI", frame);
    assert_eq!(
        (&found["matched"], &found["refuted"]),
        (&serde_json::json!(2), &serde_json::json!(1)),
        "{found}"
    );
    assert!(
        found.get("dirtyReaches").is_none() && found.get("firstDirtyReach").is_none(),
        "{found}"
    );
    let first = &found["firstCleanReach"];
    assert_eq!(
        (&first["depth"], &first["readings"]),
        (&serde_json::json!(1), &reached),
        "{found}"
    );
    // The refuted `dropI` state's clash rests on no reading (matching stops at the clean reach).
    assert!(found.get("countReadings").is_none(), "{found}");
}

/// `execute_kore` with `match_states` + `extra_match_states` produces bit-for-bit identical
/// `StateMatchesOutput` summaries to separate single-pattern `execute_kore` runs across all
/// programs (including branching and state-set merges), both modalities, and both
/// `proof_agreement` settings, while leaving every other field of the execution result identical
/// to a plain run without matchers.
#[test]
fn extra_match_states_matches_single_pattern_runs_bit_for_bit() {
    let mut backend = backend();
    let targets = [
        done(5),
        head("b", 5, false),
        head("c", 99, false),
        head("loop", 1, true),
        open_requires(),
    ];
    for program in PROGRAMS {
        for modality in MODALITIES {
            for proof_agreement in [false, true] {
                let plain_req = request(program, modality);
                let plain_json: serde_json::Value =
                    serde_json::from_str(&backend.execute_json(plain_req.clone()).unwrap())
                        .unwrap();

                let individual: Vec<serde_json::Value> = targets
                    .iter()
                    .map(|target| {
                        let result = backend
                            .execute_kore(matching(program, modality, target, proof_agreement))
                            .unwrap();
                        serde_json::to_value(matches(&result)).unwrap()
                    })
                    .collect();

                let combined_req = ExecuteRequest {
                    match_states: Some(StateMatchRequest {
                        pattern: parse_pattern(&targets[0]).unwrap(),
                        proof_agreement,
                        chain: None,
                    }),
                    extra_match_states: targets[1..]
                        .iter()
                        .map(|target| StateMatchRequest {
                            pattern: parse_pattern(target).unwrap(),
                            proof_agreement,
                            chain: None,
                        })
                        .collect(),
                    ..plain_req
                };
                let combined = backend.execute_kore(combined_req).unwrap();
                assert_eq!(
                    serde_json::to_value(matches(&combined)).unwrap(),
                    individual[0],
                    "primary state_matches mismatch on {program:?} {modality:?} proof={proof_agreement}"
                );
                assert_eq!(
                    combined.extra_state_matches.len(),
                    targets.len() - 1,
                    "{program:?} {modality:?} proof={proof_agreement}"
                );
                for (i, found) in combined.extra_state_matches.iter().enumerate() {
                    assert_eq!(
                        serde_json::to_value(found).unwrap(),
                        individual[i + 1],
                        "extra_state_matches[{i}] mismatch on {program:?} {modality:?} proof={proof_agreement}"
                    );
                }

                let mut stripped = serde_json::to_value(&combined).unwrap();
                let object = stripped.as_object_mut().unwrap();
                assert!(object.remove("stateMatches").is_some());
                assert!(object.remove("extraStateMatches").is_some());
                assert_eq!(
                    stripped, plain_json,
                    "matchers altered non-match fields on {program:?} {modality:?} proof={proof_agreement}"
                );
            }
        }
    }
}

/// On `mark(5)` under `StateSet`, the dirty branch (`me`/`ed`) reaches `<out> 5` first and the
/// clean branch (`mf`/`fd`) is absorbed into it by `ExplorationMerge::absorbs`. Every extra
/// matcher receives its recorded `MatchMark` and replays `StateMatcher::absorbed`, reporting the
/// exact clean reach whether or not `match_states` is also set.
#[test]
fn extra_match_states_clean_merged_arrival_replays_absorbed_for_every_matcher() {
    let mut backend = backend();
    let expected_done = serde_json::to_value(matches(
        &backend
            .execute_kore(matching(
                ("mark", 5),
                ResultModalityOutput::StateSet,
                &done(5),
                false,
            ))
            .unwrap(),
    ))
    .unwrap();
    let expected_e = serde_json::to_value(matches(
        &backend
            .execute_kore(matching(
                ("mark", 5),
                ResultModalityOutput::StateSet,
                &head("e", 5, false),
                false,
            ))
            .unwrap(),
    ))
    .unwrap();

    // Case 1: both primary `match_states` and `extra_match_states` set.
    let with_primary = backend
        .execute_kore(ExecuteRequest {
            match_states: Some(StateMatchRequest::new(
                parse_pattern(&head("e", 5, false)).unwrap(),
            )),
            extra_match_states: vec![
                StateMatchRequest::new(parse_pattern(&done(5)).unwrap()),
                StateMatchRequest::new(parse_pattern(&head("c", 99, false)).unwrap()),
            ],
            ..request(("mark", 5), ResultModalityOutput::StateSet)
        })
        .unwrap();
    assert_eq!(
        serde_json::to_value(matches(&with_primary)).unwrap(),
        expected_e
    );
    assert_eq!(
        serde_json::to_value(&with_primary.extra_state_matches[0]).unwrap(),
        expected_done
    );
    let done_match = &with_primary.extra_state_matches[0];
    assert!(done_match.first_dirty_reach.is_some());
    let clean = done_match
        .first_clean_reach
        .as_ref()
        .expect("extra matcher must receive clean reach via absorbed merge");
    assert_eq!(clean.depth, 2);
    assert!(clean.diagnostics.is_empty());

    // Case 2: `match_states: None` with only `extra_match_states`.
    let extras_only = backend
        .execute_kore(ExecuteRequest {
            match_states: None,
            extra_match_states: vec![
                StateMatchRequest::new(parse_pattern(&done(5)).unwrap()),
                StateMatchRequest::new(parse_pattern(&head("e", 5, false)).unwrap()),
            ],
            ..request(("mark", 5), ResultModalityOutput::StateSet)
        })
        .unwrap();
    assert!(extras_only.state_matches.is_none());
    assert_eq!(
        serde_json::to_value(&extras_only.extra_state_matches[0]).unwrap(),
        expected_done
    );
    assert_eq!(
        serde_json::to_value(&extras_only.extra_state_matches[1]).unwrap(),
        expected_e
    );
}

/// An `extra_match_states` entry carrying a `chain` is rejected before execution because chains
/// alter `Arrival::chain` merge keys.
#[test]
fn extra_match_states_rejects_chain() {
    let mut backend = backend();
    let error = backend
        .execute_kore(ExecuteRequest {
            extra_match_states: vec![StateMatchRequest {
                pattern: parse_pattern(&done(5)).unwrap(),
                proof_agreement: false,
                chain: Some(ChainRequest {
                    steps: vec![ChainStepRequest {
                        pattern: parse_pattern(&done(5)).unwrap(),
                        imports: Vec::new(),
                        exports: Vec::new(),
                        unless: None,
                    }],
                    partial_cap: 4,
                }),
            }],
            ..request(("go", 5), ResultModalityOutput::StateSet)
        })
        .unwrap_err();
    let message = error.to_string();
    assert!(
        message.contains("extraMatchStates") && message.contains("chain"),
        "unexpected error: {message}"
    );
}

/// An `extra_match_states` entry introducing an out-of-range MInt literal not already present in
/// the request is rejected before execution so it cannot pollute `request_literals` / leaf
/// readings in default mode or abort the run at depth 0 in strict mode.
#[test]
fn extra_match_states_rejects_new_out_of_range_mint_literal() {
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
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let error = backend
            .execute_kore(ExecuteRequest {
                reading_mode: mode,
                extra_match_states: vec![StateMatchRequest::new(
                    parse_pattern(r#"hold{}(\dv{SortMInt{Sort8{}}}("256p8"))"#).unwrap(),
                )],
                ..ExecuteRequest::new(parse_pattern("start{}()").unwrap())
            })
            .unwrap_err();
        let message = error.to_string();
        assert!(
            message.contains("extraMatchStates[0]") && message.contains("256p8"),
            "{mode:?}: unexpected error: {message}"
        );
    }

    // Contrast: an in-range MInt literal in `extra_match_states` runs cleanly without adding
    // any `mint-literal-out-of-range` reading to the execution (tested in both Default over a
    // rewrite step and Strict at depth 0).
    let clean_default = backend
        .execute_kore(ExecuteRequest {
            reading_mode: ReadingModeArg::Default,
            extra_match_states: vec![StateMatchRequest::new(
                parse_pattern(r#"hold{}(\dv{SortMInt{Sort8{}}}("0p8"))"#).unwrap(),
            )],
            ..ExecuteRequest::new(parse_pattern("start{}()").unwrap())
        })
        .unwrap();
    assert_eq!(clean_default.extra_state_matches.len(), 1);
    assert!(
        clean_default.extra_state_matches[0].first_clean_reach.is_some(),
        "{clean_default:#?}"
    );
    assert!(
        !clean_default.leaves[0]
            .readings
            .iter()
            .any(|r| r.parameter == "mint-literal-out-of-range"),
        "{clean_default:#?}"
    );

    let clean_strict = backend
        .execute_kore(ExecuteRequest {
            reading_mode: ReadingModeArg::Strict,
            extra_match_states: vec![StateMatchRequest::new(
                parse_pattern(r#"hold{}(\dv{SortMInt{Sort8{}}}("0p8"))"#).unwrap(),
            )],
            ..ExecuteRequest::new(
                parse_pattern(r#"hold{}(\dv{SortMInt{Sort8{}}}("0p8"))"#).unwrap(),
            )
        })
        .unwrap();
    assert_eq!(clean_strict.extra_state_matches.len(), 1);
    assert!(
        clean_strict.extra_state_matches[0].first_clean_reach.is_some(),
        "{clean_strict:#?}"
    );
    assert!(clean_strict.leaves[0].readings.is_empty());
}
