//! State-defined events over complete generated configurations.

use crate::cache;
use crate::step_support;
use crate::support;

use std::time::Duration;

use k_rust::backend::{Backend, BackendOptions};
use k_rust::definition::AttributeKey;
use k_rust::kast::{Sort as KastSort, Term};
use k_rust::kompile::CompileOptions;
use k_rust::kompile::initial_configuration::kore_sort;
use k_rust::kore::{ast::Pattern, parser::parse_definition};
use kink_native::bridge::{BridgeContext, BridgeFailure, paths_from_steps, tree_from_steps};
use kink_native::execution::{ExecutionAdapter, ExecutionBudget, SolverProfile, SteppedExecution};
use kink_native::feasibility::{BackendRelations, TestInitialState};
use kink_native::step_events::{
    ObservationDecider, StepEventSpec, StepObservation, StepObservationError, StepPresence,
};
use kink_native::{NativeValidator, ValidatedDefinition};
use kink_patch::{Edit, InsertPosition, Patch, TermRef};
use kink_pattern::{
    EventPresence, ExecutionTerminalKind, Feasibility, PathInput, RelationDecider,
    RelationDecision, SymbolSorts, TermRelation,
};

const BUDGET: ExecutionBudget = ExecutionBudget {
    time: Duration::from_secs(30),
    max_simplification_iterations: 1000,
    max_depth: None,
    max_breadth: None,
};

fn app(symbol: &str, args: Vec<Pattern>) -> Pattern {
    support::app(symbol, args)
}

fn contains_symbol(pattern: &Pattern, name: &str) -> bool {
    match pattern {
        Pattern::Application { symbol, arguments } => {
            symbol.name == name || arguments.iter().any(|arg| contains_symbol(arg, name))
        }
        Pattern::And { arguments, .. } => arguments.iter().any(|arg| contains_symbol(arg, name)),
        _ => false,
    }
}

fn contains_domain_value(pattern: &Pattern, sort_name: &str, bytes: &[u8]) -> bool {
    match pattern {
        Pattern::DomainValue { sort, value } => {
            *sort == kore_sort(sort_name) && value.as_bytes() == bytes
        }
        Pattern::Application { arguments, .. } | Pattern::And { arguments, .. } => arguments
            .iter()
            .any(|argument| contains_domain_value(argument, sort_name, bytes)),
        _ => false,
    }
}

fn symmem_program() -> Pattern {
    let z = || app("Lblz", vec![]);
    let address = || app("Lbladdr", vec![z()]);
    let value = || app("Lbls", vec![z()]);
    app(
        "Lblseq",
        vec![
            app("Lblwrite", vec![address(), value()]),
            app(
                "Lblseq",
                vec![
                    app("Lblload", vec![address(), value()]),
                    app("Lblhalt", vec![]),
                ],
            ),
        ],
    )
}

fn event_presences(
    fixture: &str,
    module: &str,
    state: &Pattern,
    specs: Vec<StepEventSpec>,
) -> Vec<Vec<(String, EventPresence)>> {
    let side = cache::validator(fixture)
        .compile_baseline()
        .expect("fixture compiles");
    paths_for(&side, &side, module, state, specs)
        .iter()
        .map(|path| {
            path.events
                .iter()
                .map(|event| (event.constructor.clone(), event.presence.clone()))
                .collect()
        })
        .collect()
}

fn certain(names: &[&str]) -> Vec<(String, EventPresence)> {
    names
        .iter()
        .map(|name| ((*name).into(), EventPresence::Certain))
        .collect()
}

fn run_steps(side: &ValidatedDefinition, module: &str, state: &Pattern) -> SteppedExecution {
    let mut backend = Backend::new(
        &side.artifacts().definition_kore,
        module,
        BackendOptions::default(),
    )
    .expect("backend");
    ExecutionAdapter::with_profile(SolverProfile::BUILD)
        .execute_steps(&mut backend, state, BUDGET)
        .expect("execution")
        .expect("step run")
}

fn paths_for(
    baseline: &ValidatedDefinition,
    side: &ValidatedDefinition,
    module: &str,
    state: &Pattern,
    specs: Vec<StepEventSpec>,
) -> Vec<PathInput> {
    let execution = run_steps(side, module, state);
    bridge_steps(baseline, module, state, specs, &execution).expect("steps bridge")
}

/// `execution` bridged with `specs` under `baseline`'s decider.
fn bridge_steps(
    baseline: &ValidatedDefinition,
    module: &str,
    state: &Pattern,
    specs: Vec<StepEventSpec>,
    execution: &SteppedExecution,
) -> Result<Vec<PathInput>, BridgeFailure> {
    let mut baseline_backend = Backend::new(
        &baseline.artifacts().definition_kore,
        module,
        BackendOptions::default(),
    )
    .expect("baseline backend");
    let observation =
        StepObservation::new(&mut baseline_backend, specs).expect("declarations validate");
    let sorts = SymbolSorts::from_definition(
        &parse_definition(&baseline.artifacts().definition_kore).expect("compiled KORE parses"),
    );
    let normal = |_: &Pattern| ExecutionTerminalKind::Normal;
    baseline_backend
        .with_solver(None, |definition, solver| {
            let decider =
                ObservationDecider::new(definition, solver, TestInitialState::of_test(state));
            let bridged = paths_from_steps(
                &BridgeContext {
                    test_id: "identity",
                    classify: &normal,
                    sorts: &sorts,
                },
                execution,
                &observation,
                &decider,
            );
            // The shared-prefix bridge the runner uses reads the same paths, or refuses alike.
            let tree = tree_from_steps(
                &BridgeContext {
                    test_id: "identity",
                    classify: &normal,
                    sorts: &sorts,
                },
                execution,
                &observation,
                &decider,
            );
            match (&bridged, &tree) {
                (Ok(bridged), Ok(tree)) => assert_eq!(tree.tree.paths(), bridged.paths),
                (Err(_), Err(_)) => {}
                _ => panic!("the bridges disagree: {bridged:?} {tree:?}"),
            }
            Ok::<_, k_rust::backend::BackendError>(bridged.map(|bridged| bridged.paths))
        })
        .expect("baseline decider")
}

/// EXECUNWRIT-2: a stepped state k-rust marks `unwritable` (a rewrite's `beforeUnwritable` or
/// `afterUnwritable`, or the leaf's own mark; kink-native `SteppedExecution::unwritable`) is not
/// its KORE, so every event of a step it begins or ends is undecided, never certain or absent;
/// the steps beside it are judged as before. Marks out of the states' shape refuse the bridge.
/// The same run unmarked gives its certain events.
#[test]
fn a_marked_stepped_state_leaves_its_steps_events_undecided() {
    let state = support::initial_state(symmem_program(), "SortProg");
    let side = cache::validator("symmem.k")
        .compile_baseline()
        .expect("symmem compiles");
    let mut execution = run_steps(&side, "SYMMEM", &state);
    let presences = |execution: &SteppedExecution| {
        bridge_steps(
            &side,
            "SYMMEM",
            &state,
            step_support::symmem(true),
            execution,
        )
        .map(|paths| {
            paths
                .iter()
                .map(|path| {
                    path.events
                        .iter()
                        .map(|event| (event.step, event.presence.clone()))
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        })
    };
    let unmarked = presences(&execution).expect("bridges");
    let [events] = unmarked.as_slice() else {
        panic!("one path: {unmarked:?}")
    };
    assert!(
        events.len() == 2
            && events
                .iter()
                .all(|(_, presence)| *presence == EventPresence::Certain),
        "{events:?}"
    );
    assert_eq!(execution.unwritable[0].len(), execution.states[0].len());
    assert!(execution.unwritable[0].iter().all(Option::is_none));
    // Mark the last state: the last step's events are undecided, the earlier ones certain.
    let last = execution.states[0].len() - 1;
    let last_step = u64::try_from(last - 1).expect("step");
    execution.unwritable[0][last] = Some(k_rust::backend::UnwritableOutput {
        sort: "SortL{}".to_owned(),
        role: k_rust::backend::CollectionRoleOutput::Unit,
        entry: "kk:t794-collection-sort-keys".to_owned(),
    });
    let marked = presences(&execution).expect("bridges");
    let [marked_events] = marked.as_slice() else {
        panic!("one path: {marked:?}")
    };
    assert!(
        marked_events.iter().any(|(step, _)| *step == last_step),
        "{marked_events:?}"
    );
    for (step, presence) in marked_events {
        let expected = if *step == last_step {
            EventPresence::Undecided
        } else {
            EventPresence::Certain
        };
        assert_eq!(*presence, expected, "step {step}: {marked_events:?}");
    }
    execution.unwritable[0].pop();
    assert!(matches!(
        presences(&execution),
        Err(BridgeFailure::UndecodableState(_))
    ));
}

#[test]
fn symmem_ground_whole_and_pre_state_events() {
    let state = support::initial_state(symmem_program(), "SortProg");
    for whole in [true, false] {
        assert_eq!(
            event_presences("symmem.k", "SYMMEM", &state, step_support::symmem(whole)),
            [certain(&["memoryWrite", "memoryLoad"])],
            "whole={whole}"
        );
    }
    let validator = cache::validator("symmem.k");
    let side = validator.compile_baseline().expect("symmem compiles");
    let paths = paths_for(&side, &side, "SYMMEM", &state, step_support::symmem(true));
    assert_eq!(paths.len(), 1);
    let expected = vec![
        app("Lbladdr", vec![app("Lblz", vec![])]),
        app("Lbls", vec![app("Lblz", vec![])]),
    ];
    assert_eq!(paths[0].events[0].payload, expected);
    assert_eq!(paths[0].events[1].payload, expected);
}

#[test]
fn counter_whole_transition_counts_two_increments() {
    let z = || app("Lblz", vec![]);
    let s = |arg| app("Lbls", vec![arg]);
    let state = support::initial_state(app("Lblcounter", vec![z(), s(s(z()))]), "SortCounter");
    assert_eq!(
        event_presences("counter.k", "COUNTER", &state, step_support::counter(true)),
        [certain(&["increment", "increment"])],
    );
}

#[test]
fn guardedmem_fault_step_emits_no_whole_transition_load() {
    let operation = app(
        "Lblload",
        vec![app("Lbladdr", vec![support::int(-1)]), support::int(7)],
    );
    let state = support::initial_state(
        app("Lblseq", vec![operation, app("Lblhalt", vec![])]),
        "SortProg",
    );
    assert_eq!(
        event_presences(
            "guardedmem.k",
            "GUARDEDMEM",
            &state,
            step_support::guardedmem(true)
        ),
        [Vec::new()],
    );
}

fn bare_spec(pre: Pattern, payload: &[&str]) -> StepEventSpec {
    StepEventSpec {
        constructor: "tick".into(),
        pre,
        post: None,
        payload: payload.iter().map(|name| (*name).into()).collect(),
    }
}

fn string_value(bytes: &[u8]) -> Pattern {
    Pattern::DomainValue {
        sort: kore_sort("SortString"),
        value: bytes.to_vec().into(),
    }
}

fn custom_value(sort: &str, bytes: &[u8]) -> Pattern {
    Pattern::DomainValue {
        sort: kore_sort(sort),
        value: bytes.to_vec().into(),
    }
}

fn string_definition(result: &str) -> (ValidatedDefinition, std::path::PathBuf) {
    let directory = std::env::temp_dir().join(format!(
        "so03-string-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock")
            .as_nanos()
    ));
    std::fs::create_dir(&directory).expect("temporary definition directory");
    let source = format!(
        "module STRINGS-SYNTAX\n  imports INT-SYNTAX\n  imports STRING-SYNTAX\n  imports FLOAT-SYNTAX\n  syntax Prog ::= step(Int) [symbol(step)]\n                | done(String) [symbol(done)]\nendmodule\nmodule STRINGS\n  imports STRINGS-SYNTAX\n  imports INT\n  imports STRING\n  imports FLOAT\n  configuration <k> .K </k>\n  rule [step]: step(_N) => done({result})\nendmodule\n"
    );
    let path = directory.join("strings.k");
    std::fs::write(&path, source).expect("definition source");
    let side = NativeValidator::bind(
        support::load_path(&path, "STRINGS"),
        CompileOptions::default(),
    )
    .compile_baseline()
    .expect("string definition compiles");
    (side, directory)
}

fn validation_backend() -> Backend {
    let validator = cache::validator("symmem.k");
    let side = validator.compile_baseline().expect("symmem compiles");
    Backend::new(
        &side.artifacts().definition_kore,
        "SYMMEM",
        BackendOptions::default(),
    )
    .expect("backend")
}

#[test]
fn declaration_validation_has_one_refusal_for_each_rule() {
    let top = || support::var("X", "SortGeneratedTopCell");
    let pure = |specs: Vec<StepEventSpec>| StepObservation::vocabulary_of(&specs);
    assert!(matches!(
        pure(vec![bare_spec(top(), &["Missing"])]),
        Err(StepObservationError::MissingPayload(_))
    ));
    assert!(matches!(
        pure(vec![bare_spec(
            support::var("X!1", "SortGeneratedTopCell"),
            &[]
        )]),
        Err(StepObservationError::ReservedVariable(_))
    ));
    assert!(matches!(
        pure(vec![
            bare_spec(top(), &["X"]),
            bare_spec(support::var("X", "SortInt"), &["X"])
        ]),
        Err(StepObservationError::ConstructorSorts(_))
    ));

    let mut backend = validation_backend();
    let mut validate = |pre| StepObservation::new(&mut backend, vec![bare_spec(pre, &[])]);
    assert!(matches!(
        validate(app("Lblmissing", vec![])),
        Err(StepObservationError::Internalization(_))
    ));
    assert!(matches!(
        validate(support::k_config(
            support::var("P", "SortInt"),
            "SortProg",
            "R",
            "C"
        )),
        Err(StepObservationError::VariableSort(_))
    ));
    assert!(matches!(
        validate(Pattern::DomainValue {
            sort: kore_sort("SortInt"),
            value: "00".into()
        }),
        Err(StepObservationError::NonCanonicalValue(_))
    ));
    assert!(matches!(
        validate(Pattern::And {
            sort: kore_sort("SortGeneratedTopCell"),
            arguments: vec![top(), top()],
        }),
        Err(StepObservationError::UnsupportedPattern(_))
    ));

    let validator = cache::validator("residue.k");
    let side = validator.compile_baseline().expect("residue compiles");
    let mut residue = Backend::new(
        &side.artifacts().definition_kore,
        "RESIDUE",
        BackendOptions::default(),
    )
    .expect("residue backend");
    let function = app("Lblf", vec![support::int(1)]);
    let operation = app("Lblwrite", vec![function]);
    let pre = support::k_config(
        app("Lblseq", vec![operation, support::var("P", "SortProg")]),
        "SortProg",
        "R",
        "C",
    );
    assert!(matches!(
        StepObservation::new(&mut residue, vec![bare_spec(pre, &[])]),
        Err(StepObservationError::NonFreeSymbol(_))
    ));
}

#[test]
fn paths_are_ordered_canonically_and_duplicates_merged() {
    let validator = cache::validator("nd.k");
    let side = validator.compile_baseline().expect("nd compiles");
    let state = support::initial_state(app("Lblstart", vec![]), "SortS");
    let raw = run_steps(&side, "ND", &state);
    assert_eq!(raw.states.len(), 2);
    let raw_targets = raw
        .states
        .iter()
        .map(|states| {
            if states.iter().any(|state| contains_symbol(state, "Lblmid1")) {
                "Lblmid1"
            } else if states.iter().any(|state| contains_symbol(state, "Lblmid2")) {
                "Lblmid2"
            } else {
                panic!("raw branch lacks a mid state")
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(raw_targets, ["Lblmid1", "Lblmid2"], "raw leaf order");
    let specs = [("b", "Lblmid1"), ("a", "Lblmid2")]
        .into_iter()
        .map(|(constructor, target)| StepEventSpec {
            constructor: constructor.into(),
            pre: support::k_config(app("Lblstart", vec![]), "SortS", "R", "C"),
            post: Some(support::k_config(app(target, vec![]), "SortS", "R", "C2")),
            payload: vec![],
        })
        .collect();
    let paths = paths_for(&side, &side, "ND", &state, specs);
    assert_eq!(paths.len(), 2, "distinct event traces remain distinct");
    assert_eq!(paths[0].events[0].constructor, "a");
    assert_eq!(paths[1].events[0].constructor, "b");
    assert_eq!(paths[0].path_key.as_deref(), Some("leaf:0"));
    assert_eq!(paths[1].path_key.as_deref(), Some("leaf:1"));
    assert_eq!(paths[0].events[0].index, 0);
    assert_eq!(paths[1].events[0].index, 0);
    assert_ne!(paths[0], paths[1], "distinct PathInputs are retained");
}

#[test]
fn symbolic_choose_has_one_conditional_branch_only_with_z3() {
    let validator = cache::validator("counter.k");
    let side = validator.compile_baseline().expect("counter compiles");
    let state = support::initial_state(
        app("Lblchoose", vec![support::var("B", "SortBool")]),
        "SortControl",
    );
    let paths = paths_for(&side, &side, "COUNTER", &state, step_support::counter(true));
    if cfg!(feature = "z3") {
        assert_eq!(paths.len(), 2, "branch and fallback leaves");
        let with_event: Vec<_> = paths
            .iter()
            .filter(|path| {
                path.events
                    .iter()
                    .any(|event| event.constructor == "branchTaken")
            })
            .collect();
        assert_eq!(with_event.len(), 1);
        match &with_event[0].events[0].presence {
            EventPresence::Certain => {}
            EventPresence::Conditional(relations) => assert_eq!(
                relations,
                &[TermRelation {
                    left: support::var("B", "SortBool"),
                    right: Pattern::DomainValue {
                        sort: kore_sort("SortBool"),
                        value: "true".into(),
                    },
                }],
            ),
            EventPresence::Undecided => panic!("branch event is undecided"),
        }
        assert_eq!(
            paths.iter().filter(|path| path.events.is_empty()).count(),
            1
        );
    } else {
        assert_eq!(paths.len(), 1, "one indeterminate leaf without a solver");
        assert!(paths[0].events.is_empty());
        let raw = run_steps(&side, "COUNTER", &state);
        assert_eq!(raw.adapted.leaves().len(), 1);
        assert_eq!(raw.states.len(), 1);
        assert_eq!(raw.states[0].len(), 1, "zero steps");
    }
}

// The stepped positions of the original twelve symbolic programs (and their facade erasure)
// are pinned by `symbolic::observation_erasure_preserves_live_leaves`.
mod position_rows {
    use super::*;
    use kink_native::execution::HaltClass;
    use kink_native::feasibility::LeafFeasibility;

    fn addr(value: Pattern) -> Pattern {
        app("Lbladdr", vec![value])
    }
    fn write(address: Pattern, value: Pattern) -> Pattern {
        app("Lblwrite", vec![address, value])
    }
    fn load(address: Pattern, value: Pattern) -> Pattern {
        app("Lblload", vec![address, value])
    }
    fn seq(operation: Pattern, rest: Pattern) -> Pattern {
        app("Lblseq", vec![operation, rest])
    }

    #[test]
    fn undefined_step_keeps_its_pre_step_state_as_last_position() {
        let validator = cache::validator("symbottom.k");
        let side = validator.compile_baseline().expect("fixture compiles");
        let stop = app("Lblstop", vec![support::int(1)]);
        let state = support::initial_state(
            seq(
                write(addr(support::int(1)), support::int(5)),
                seq(load(addr(support::int(1)), support::int(5)), stop.clone()),
            ),
            "SortProg",
        );
        let execution = run_steps(&side, "SYMBOTTOM", &state);
        let [leaf] = execution.adapted.leaves() else {
            panic!("one leaf")
        };
        assert_eq!(
            (leaf.halt, leaf.branch.depth, leaf.feasibility),
            (HaltClass::Trivial, 2, LeafFeasibility::Syntactic)
        );
        assert_eq!(execution.states[0].len(), 3);
        assert_eq!(
            execution.states[0].last(),
            Some(&support::initial_state(stop, "SortProg")),
            "undefined step adds no successor position"
        );
        assert_eq!(
            paths_for(
                &side,
                &side,
                "SYMBOTTOM",
                &state,
                step_support::int_memory(true)
            )[0]
            .events
            .len(),
            2,
            "undefined step emits no event"
        );
    }
}

// ---------------------------------------------------------------- SO-09 close-out audits

/// The bridged paths of `state` on `side`, with `specs` validated and decided by `side`'s own
/// decider (the baseline's, in these single-definition rows).
fn bridged_for(
    side: &ValidatedDefinition,
    module: &str,
    state: &Pattern,
    specs: Vec<StepEventSpec>,
) -> (kink_native::bridge::BridgedPaths, Backend) {
    let execution = run_steps(side, module, state);
    let mut backend = Backend::new(
        &side.artifacts().definition_kore,
        module,
        BackendOptions::default(),
    )
    .expect("backend");
    let observation = StepObservation::new(&mut backend, specs).expect("declarations validate");
    let sorts = SymbolSorts::from_definition(
        &parse_definition(&side.artifacts().definition_kore).expect("compiled KORE parses"),
    );
    let normal = |_: &Pattern| ExecutionTerminalKind::Normal;
    let bridged = backend
        .with_solver(None, |definition, solver| {
            let decider =
                ObservationDecider::new(definition, solver, TestInitialState::of_test(state));
            Ok::<_, k_rust::backend::BackendError>(
                paths_from_steps(
                    &BridgeContext {
                        test_id: "audit",
                        classify: &normal,
                        sorts: &sorts,
                    },
                    &execution,
                    &observation,
                    &decider,
                )
                .expect("steps bridge"),
            )
        })
        .expect("decider");
    (bridged, backend)
}

/// A one-arm plan over `constructors` joined by `relation`, without payload clauses.
fn chain_plan(
    vocabulary: &kink_pattern::EventVocabulary,
    constructors: &[&str],
    relation: kink_pattern::Relation,
) -> kink_pattern::PatternPlan {
    kink_pattern::PatternPlan::new(
        vocabulary,
        Vec::new(),
        vec![kink_pattern::PatternArm {
            atoms: constructors
                .iter()
                .map(|constructor| kink_pattern::Atom {
                    constructor: (*constructor).into(),
                    payload: Vec::new(),
                })
                .collect(),
            relations: vec![relation; constructors.len() - 1],
        }],
        None,
    )
    .expect("plan")
}

fn whole_step(constructor: &str, pre: Pattern, post: Pattern, payload: &[&str]) -> StepEventSpec {
    StepEventSpec {
        constructor: constructor.into(),
        pre: support::k_config(pre, "SortProg", "R", "C"),
        post: Some(support::k_config(post, "SortProg", "R2", "C2")),
        payload: payload.iter().map(|name| (*name).into()).collect(),
    }
}

/// Hand-written KORE (the VI-06 AT13 definition, `feasibility.rs`): `tag` is an `anywhere`
/// head without a declared `function` (`HeadRole::EquationHead`), with equations collapsing
/// `tag(s(z))` to `tag(z)` and to `tag(s(s(z)))`; `f` is a partial function and `g` a total one
/// with `g(z) = z`; `pair` is a free constructor and plays the configuration here.
const EQUATION_HEADS: &str = r#"[]
    module MAIN
        sort SortNat{} []
        symbol Lblz{}() : SortNat{} [constructor{}(), functional{}()]
        symbol Lbls{}(SortNat{}) : SortNat{} [constructor{}(), functional{}()]
        symbol Lblpair{}(SortNat{}, SortNat{}) : SortNat{} [constructor{}(), functional{}()]
        symbol Lbltag{}(SortNat{}) : SortNat{} [functional{}(), injective{}(), anywhere{}()]
        symbol Lblf{}(SortNat{}) : SortNat{} [function{}()]
        symbol Lblg{}(SortNat{}) : SortNat{} [function{}(), functional{}()]
        axiom{R} \implies{R}(
            \and{R}(
                \top{R}(),
                \and{R}(\in{SortNat{}, R}(X0:SortNat{}, Lbls{}(Lblz{}())), \top{R}())
            ),
            \equals{SortNat{}, R}(
                Lbltag{}(X0:SortNat{}),
                \and{SortNat{}}(Lbltag{}(Lblz{}()), \top{SortNat{}}())
            )
        ) [label{}("t1"), anywhere{}()]
        axiom{R} \implies{R}(
            \and{R}(
                \top{R}(),
                \and{R}(\in{SortNat{}, R}(X0:SortNat{}, Lbls{}(Lblz{}())), \top{R}())
            ),
            \equals{SortNat{}, R}(
                Lbltag{}(X0:SortNat{}),
                \and{SortNat{}}(Lbltag{}(Lbls{}(Lbls{}(Lblz{}()))), \top{SortNat{}}())
            )
        ) [label{}("t2"), anywhere{}()]
        axiom{R} \implies{R}(
            \and{R}(
                \top{R}(),
                \and{R}(\in{SortNat{}, R}(X0:SortNat{}, Lblz{}()), \top{R}())
            ),
            \equals{SortNat{}, R}(
                Lblg{}(X0:SortNat{}),
                \and{SortNat{}}(Lblz{}(), \top{SortNat{}}())
            )
        ) [label{}("g-z")]
    endmodule []"#;

/// A real-prefix path with predicate `\top`, so relations and queries are asked at all.
fn top_path(sort: &str) -> PathInput {
    PathInput {
        test_id: "audit".into(),
        path_ordinal: 0,
        path_key: None,
        complete: true,
        stop: kink_pattern::PathStop::Terminal,
        execution_stop: kink_pattern::ExecutionStop::Terminal,
        execution_terminal: None,
        events: Vec::new(),
        path_predicate: Pattern::Top {
            sort: kore_sort(sort),
        },
        equivalences: Vec::new(),
        inequalities: Vec::new(),
    }
}

/// Attack (d) of the k-rust 927b9ce6 intake (AT13 at the step level): an `anywhere` head
/// (`HeadRole::EquationHead`) in a decoded state. The walk never decomposes or clashes a
/// non-free head, so a declaration whose pattern meets `tag(..)` with another `tag(..)` or with a
/// free constructor is Undecided, never Absent; a repeated variable bound to two different
/// `tag` applications goes to the shared relation, which is Indeterminate (Undecided) unless
/// k-rust decomposes both as normal on every instance (`tag(z)` against `tag(s(s(z)))` was both
/// normal, Unequal, Absent at 927b9ce6, and is Indeterminate at 501f18b9); identical applications are Equal by identity (Certain); and a
/// payload bound to a `tag` application is Certain but not definition independent, so a
/// `with_bindings` slot over it is Unknown (SO-D4). Same in both profiles (no solver query).
#[test]
fn audit_so_equation_heads_stay_undecided_in_steps() {
    let mut backend =
        Backend::new(EQUATION_HEADS, "MAIN", BackendOptions::default()).expect("backend");
    let nat = |name: &str| support::var(name, "SortNat");
    let z = || app("Lblz", vec![]);
    let s = |value| app("Lbls", vec![value]);
    let tag = |value| app("Lbltag", vec![value]);
    let pair = |left, right| app("Lblpair", vec![left, right]);
    let initial = pair(nat("X"), nat("Y"));
    let spec = |pre: Pattern, payload: &[&str]| StepEventSpec {
        constructor: "probe".into(),
        pre,
        post: None,
        payload: payload.iter().map(|name| (*name).into()).collect(),
    };
    let rows = [
        (spec(pair(tag(z()), nat("P")), &[]), pair(tag(s(z())), z())),
        (spec(pair(s(nat("N")), nat("P")), &[]), pair(tag(z()), z())),
        (spec(pair(tag(nat("N")), nat("P")), &[]), pair(z(), z())),
        (
            spec(pair(nat("V"), nat("V")), &[]),
            pair(tag(s(z())), tag(z())),
        ),
        (
            spec(pair(nat("V"), nat("V")), &[]),
            pair(tag(nat("X")), tag(z())),
        ),
        (
            spec(pair(nat("V"), nat("V")), &[]),
            pair(tag(z()), tag(s(s(z())))),
        ),
        (
            spec(pair(nat("V"), nat("V")), &[]),
            pair(tag(nat("X")), tag(nat("X"))),
        ),
        (spec(pair(nat("P"), nat("Q")), &["P"]), pair(tag(z()), z())),
    ];
    let (presences, independent) = backend
        .with_solver(None, |definition, solver| {
            let decider =
                ObservationDecider::new(definition, solver, TestInitialState::of_test(&initial));
            let path = top_path("SortNat");
            Ok::<_, k_rust::backend::BackendError>((
                rows.iter()
                    .map(|(spec, state)| decider.classify_step(spec, state, None, &path))
                    .collect::<Vec<_>>(),
                [tag(z()), tag(nat("X")), s(z())].map(|term| decider.definition_independent(&term)),
            ))
        })
        .expect("decider");
    eprintln!("SO-09 (d): {presences:?} {independent:?}");
    assert_eq!(
        presences,
        [
            StepPresence::Undecided,
            StepPresence::Undecided,
            StepPresence::Undecided,
            StepPresence::Undecided,
            StepPresence::Undecided,
            // Re-pin R0a (finding E-14; k-rust instance_normal.rs 216849c33, 22b9d5a07): at
            // 927b9ce6 k-rust decomposed `tag(z)` and `tag(s(s(z)))` as normal (Unequal, Absent);
            // at 501f18b9 the shared relation is Indeterminate, so the row is Undecided
            // (a lost decision, fail-closed).
            StepPresence::Undecided,
            StepPresence::Certain(Vec::new()),
            StepPresence::Certain(vec![tag(z())]),
        ]
    );
    assert_eq!(independent, [false, false, true]);
}

/// Attack (e) of the k-rust 927b9ce6 intake (T-CLASH, T-FREE): k-rust's unification evidence is
/// re-checked by kink's own criteria in the shared relations. Free constructors clash
/// (`s(X)` against `z`: Unequal) and a variable below free constructors is an occurs-check
/// clash (`X` against `s(X)`: Unequal). A k-rust `HeadClash` between an `EquationHead` normal
/// form and a constructor (`tag(z)` against `s(z)`, `tag(z)` against `z`) is not accepted: kink
/// requires both roots free (or free against an injection), so it is Indeterminate; nor is a
/// cycle through a non-free head (`X` against `tag(s(X))`, `X` against `g(s(X))`). Sort
/// injections with incomparable sources (`subsort_steps.k`: `inj{Small,Large}(a)` against
/// `inj{Other,Large}(b)`) give k-rust's sort evidence, which kink never counts as a clash
/// (Indeterminate; the step walk decides that pair itself, by `free_top`, in
/// `injections_match_modulo_subsorts`). `ArgumentLengthsDiffer` is not expressible: both sides
/// internalize against one symbol table, which checks arity first. Exactness (a solver Sat
/// counts only when `translation_exactness` is `Exact`) is pinned by `feasibility.rs`
/// `solver_sat_counts_only_for_the_exact_relation_query` and `symbolic.rs`
/// `z3_sat_on_abstracted_query_is_not_a_witness`. Same in both profiles.
#[test]
fn audit_so_unification_evidence_is_rechecked_by_kink() {
    use RelationDecision::{Indeterminate, Unequal};
    let mut backend =
        Backend::new(EQUATION_HEADS, "MAIN", BackendOptions::default()).expect("backend");
    let nat = |name: &str| support::var(name, "SortNat");
    let z = || app("Lblz", vec![]);
    let s = |value| app("Lbls", vec![value]);
    let tag = |value| app("Lbltag", vec![value]);
    let g = |value| app("Lblg", vec![value]);
    let initial = app("Lblpair", vec![nat("X"), nat("Y")]);
    let heads = backend
        .with_solver(None, |definition, solver| {
            let relations =
                BackendRelations::shared(definition, solver, TestInitialState::of_test(&initial));
            let path = top_path("SortNat");
            Ok::<_, k_rust::backend::BackendError>(
                [
                    (s(nat("X")), z()),
                    (nat("X"), s(nat("X"))),
                    (tag(z()), s(z())),
                    (tag(z()), z()),
                    (nat("X"), tag(s(nat("X")))),
                    (nat("X"), g(s(nat("X")))),
                ]
                .map(|(left, right)| relations.relate(&path, &[], &left, &right)),
            )
        })
        .expect("relations");
    eprintln!("SO-09 (e) heads: {heads:?}");
    assert_eq!(
        heads,
        [
            Unequal,
            Unequal,
            Indeterminate,
            Indeterminate,
            Indeterminate,
            Indeterminate
        ]
    );

    let validator = cache::validator("subsort_steps.k");
    let side = validator
        .compile_baseline()
        .expect("subsort fixture compiles");
    let inj = |source: &str, value| {
        k_rust::kompile::initial_configuration::kore_application(
            "inj",
            vec![kore_sort(source), kore_sort("SortLarge")],
            vec![value],
        )
    };
    let initial = support::initial_state(
        app("Lblstep", vec![support::var("L", "SortLarge")]),
        "SortProg",
    );
    let mut backend = Backend::new(
        &side.artifacts().definition_kore,
        "SUBSORT'Unds'STEPS",
        BackendOptions::default(),
    )
    .expect("backend");
    let sorts = backend
        .with_solver(None, |definition, solver| {
            let relations =
                BackendRelations::shared(definition, solver, TestInitialState::of_test(&initial));
            let path = top_path("SortGeneratedTopCell");
            Ok::<_, k_rust::backend::BackendError>(
                [
                    (
                        inj("SortSmall", app("Lbla", vec![])),
                        inj("SortOther", app("Lblb", vec![])),
                    ),
                    (inj("SortSmall", app("Lbla", vec![])), app("Lblc", vec![])),
                ]
                .map(|(left, right)| relations.relate(&path, &[], &left, &right)),
            )
        })
        .expect("relations");
    eprintln!("SO-09 (e) sorts: {sorts:?}");
    assert_eq!(sorts, [Indeterminate, Unequal]);
}

mod kink_tier {
    use super::*;

    #[test]
    #[ignore = "kink"]
    fn missing_stepped_states_refuse_the_whole_bridge() {
        let validator = cache::validator("symmem.k");
        let side = validator.compile_baseline().expect("symmem compiles");
        let state = support::initial_state(symmem_program(), "SortProg");
        let mut execution = run_steps(&side, "SYMMEM", &state);
        assert_eq!(execution.states.len(), execution.adapted.leaves().len());
        execution.states.pop();
        let mut backend = Backend::new(
            &side.artifacts().definition_kore,
            "SYMMEM",
            BackendOptions::default(),
        )
        .expect("backend");
        let observation =
            StepObservation::new(&mut backend, step_support::symmem(true)).expect("observation");
        let sorts = SymbolSorts::from_definition(
            &parse_definition(&side.artifacts().definition_kore).expect("compiled KORE parses"),
        );
        let normal = |_: &Pattern| ExecutionTerminalKind::Normal;
        backend
            .with_solver(None, |definition, solver| {
                let decider =
                    ObservationDecider::new(definition, solver, TestInitialState::of_test(&state));
                let result = paths_from_steps(
                    &BridgeContext {
                        test_id: "missing",
                        classify: &normal,
                        sorts: &sorts,
                    },
                    &execution,
                    &observation,
                    &decider,
                );
                assert!(matches!(result, Err(BridgeFailure::UndecodableState(_))));
                Ok::<_, k_rust::backend::BackendError>(())
            })
            .expect("baseline decider");
    }

    /// SO-AT3: a Conditional event at a NextEvent gap. `nextgap.k` runs `go(B)` to `mid(B)`, then
    /// `mid(B) => fin requires B`, then `fin => halt`. Under Z3 the run splits into the path that
    /// reaches `halt` (path condition B) and a stuck remainder at `mid(B)` (not B). On the first,
    /// `goMid` (step 0) and `finHalt` (step 2) are Certain and `midFin` (step 1, declared on
    /// `mid(true)`) is Conditional{B = true}. `goMid NextEvent finHalt` must skip the Conditional
    /// event, so its only candidate is indeterminate and the plan is Unknown: never Match (the
    /// skip needs the event's absence, which no instance of that path has) and never NoMatch. The
    /// controls decide: `goMid EventuallyAfter finHalt` and `midFin NextEvent finHalt` (whose
    /// Conditional relation is feasible on that path) are Match. Without Z3 the condition is
    /// undecided: one Indeterminate leaf at `mid(B)` after `goMid`, so every plan is Unknown.
    #[test]
    #[ignore = "kink"]
    fn audit_so_at3_conditional_event_at_a_next_event_gap_is_unknown() {
        use kink_pattern::{PatternOutcome, Relation};
        let validator = cache::validator("nextgap.k");
        let side = validator.compile_baseline().expect("nextgap compiles");
        let bool_var = || support::var("B", "SortBool");
        let truth = Pattern::DomainValue {
            sort: kore_sort("SortBool"),
            value: "true".into(),
        };
        let specs = vec![
            whole_step(
                "goMid",
                app("Lblgo", vec![bool_var()]),
                app("Lblmid", vec![bool_var()]),
                &[],
            ),
            whole_step(
                "midFin",
                app("Lblmid", vec![truth]),
                app("Lblfin", vec![]),
                &[],
            ),
            whole_step(
                "finHalt",
                app("Lblfin", vec![]),
                app("Lblhalt", vec![]),
                &[],
            ),
        ];
        let vocabulary = StepObservation::vocabulary_of(&specs).expect("vocabulary");
        let state = support::initial_state(
            app("Lblgo", vec![support::var("X", "SortBool")]),
            "SortProg",
        );
        let (bridged, mut backend) = bridged_for(&side, "NEXTGAP", &state, specs);
        let events = bridged
            .paths
            .iter()
            .map(|path| {
                path.events
                    .iter()
                    .map(|event| (event.constructor.clone(), event.presence.clone()))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        eprintln!(
            "SO-AT3 events: {events:?}; collection {:?}",
            bridged.collection
        );
        let context = kink_pattern::EvaluationContext {
            test_id: "audit".into(),
            bounds: BUDGET.bounds(),
            vocabulary: vocabulary.clone(),
            symbol_sorts: SymbolSorts::from_definition(
                &parse_definition(&side.artifacts().definition_kore).expect("compiled KORE parses"),
            ),
        };
        let outcomes = backend
            .with_solver(None, |definition, solver| {
                let relations =
                    BackendRelations::shared(definition, solver, TestInitialState::of_test(&state));
                Ok::<_, k_rust::backend::BackendError>(
                    [
                        (["goMid", "finHalt"], Relation::NextEvent),
                        (["goMid", "finHalt"], Relation::EventuallyAfter),
                        (["midFin", "finHalt"], Relation::NextEvent),
                    ]
                    .map(|(constructors, relation)| {
                        kink_pattern::evaluate_with(
                            &context,
                            &chain_plan(&vocabulary, &constructors, relation),
                            &bridged.paths,
                            &bridged.collection,
                            None,
                            kink_pattern::EvaluationOptions {
                                stable_path_keys: true,
                                search_policy: kink_pattern::SearchPolicy::Exhaustive,
                                input_error: false,
                            },
                            &relations,
                        )
                        .expect("evaluation")
                        .outcome
                    }),
                )
            })
            .expect("relations");
        eprintln!("SO-AT3 outcomes: {outcomes:?}");
        let conditional = |relations: Vec<TermRelation>| EventPresence::Conditional(relations);
        if cfg!(feature = "z3") {
            assert!(events.contains(&vec![
                ("goMid".to_owned(), EventPresence::Certain),
                (
                    "midFin".to_owned(),
                    conditional(vec![TermRelation {
                        left: support::var("X", "SortBool"),
                        right: Pattern::DomainValue {
                            sort: kore_sort("SortBool"),
                            value: "true".into(),
                        },
                    }])
                ),
                ("finHalt".to_owned(), EventPresence::Certain),
            ]));
            assert_eq!(
                outcomes,
                [
                    PatternOutcome::Unknown,
                    PatternOutcome::Match,
                    PatternOutcome::Match
                ]
            );
        } else {
            assert_eq!(events, [vec![("goMid".to_owned(), EventPresence::Certain)]]);
            assert_eq!(outcomes, [PatternOutcome::Unknown; 3]);
        }
    }

    /// SO-AT7 (documented as intended, README 4.3 and SO-R2): a whole-transition `memoryLoad`
    /// (`seq(load(addr(A), V), P) -> P`) fires on guardedmem's `loadFault` step when the
    /// continuation P is itself `fault`, because that step has the same (pre, post) as a successful
    /// load. W certifies "the step went to its continuation", not "the operation succeeded". The
    /// same faulting load before `halt` emits nothing, and a successful load before `fault` emits
    /// the same event. Ground, so identical in both profiles.
    #[test]
    #[ignore = "kink"]
    fn audit_so_at7_whole_load_fires_on_a_fault_continuation() {
        let program = |address: i64, continuation: &str| {
            support::initial_state(
                app(
                    "Lblseq",
                    vec![
                        app(
                            "Lblload",
                            vec![app("Lbladdr", vec![support::int(address)]), support::int(7)],
                        ),
                        app(continuation, vec![]),
                    ],
                ),
                "SortProg",
            )
        };
        let presences = |address, continuation| {
            event_presences(
                "guardedmem.k",
                "GUARDEDMEM",
                &program(address, continuation),
                step_support::guardedmem(true),
            )
        };
        assert_eq!(presences(-1, "Lblfault"), [certain(&["memoryLoad"])]);
        assert_eq!(presences(-1, "Lblhalt"), [Vec::new()]);
        assert_eq!(presences(1, "Lblfault"), [certain(&["memoryLoad"])]);
    }

    /// Attack (b) of the k-rust 927b9ce6 intake (decision D-B, T-UNSAT): steps from a state whose
    /// path condition holds a partial `/Int` under a negation. `partialstep.k`'s `same(X, Y)` steps
    /// to `halt` where `X /Int Y <=Int X /Int Y` holds and otherwise (owise) to `other(X, Y)`, then to
    /// `done(Y)`; `pos(X, Y)` likewise under `X /Int Y >Int 0`. The owise path has the K instances
    /// Y = 0 (the division is undefined there); for `same` it has no other. Read with `/Int` total
    /// and without the definedness inside the negation, its condition would be refuted, and every
    /// event on it Absent. Measured with Z3: on the owise path `otherZero` (`other(A, 0)`) and
    /// `doneZero` (`other(A, B) -> done(0)`) are Conditional{Y = 0}, never Absent, the leaf is kept
    /// (not discarded), and the relation query at the instance Y = 0 is not Unsat (it is Unknown:
    /// `/Int` does not translate exactly). `same`'s applied path (condition Y =/=Int 0) refutes
    /// Y = 0 and decides Y = 1. Without Z3 each run is one Indeterminate leaf at the initial state:
    /// no step, no event, and no Unsat (the path is `SolverUnknown`, so no query is decided).
    ///
    /// GAP K31 (kink27's gap round): k-rust's builtin hook decides a comparison of a term with
    /// itself to its value at equal operands under the term's definedness, so `same`'s condition
    /// `X /Int Y <=Int X /Int Y` is `Y =/=Int 0` and its owise path's condition is `Y = 0`, which
    /// is exactly its set of K instances. That path is now decided: every event on it is
    /// `Certain` (the path has only the instances `Y = 0`), the instance `Y = 0` is `Sat` and
    /// `Y = 1` is `Unsat`. `pos`'s rows are unchanged.
    #[test]
    #[ignore = "kink"]
    fn audit_so_partial_condition_events_are_never_refuted() {
        use kink_pattern::Feasibility::{Sat, Unknown, Unsat};
        let validator = cache::validator("partialstep.k");
        let side = validator.compile_baseline().expect("partialstep compiles");
        let int = |name: &str| support::var(name, "SortInt");
        let specs = vec![
            whole_step(
                "toOther",
                app("Lblsame", vec![int("A"), int("B")]),
                app("Lblother", vec![int("A"), int("B")]),
                &["B"],
            ),
            whole_step(
                "toOther",
                app("Lblpos", vec![int("A"), int("B")]),
                app("Lblother", vec![int("A"), int("B")]),
                &["B"],
            ),
            bare_spec(
                support::k_config(
                    app("Lblother", vec![int("A"), support::int(0)]),
                    "SortProg",
                    "R",
                    "C",
                ),
                &["A"],
            ),
            whole_step(
                "doneZero",
                app("Lblother", vec![int("A"), int("B")]),
                app("Lbldone", vec![support::int(0)]),
                &["A"],
            ),
        ];
        let y_is = |value| {
            vec![TermRelation {
                left: int("Y"),
                right: support::int(value),
            }]
        };
        for head in ["Lblsame", "Lblpos"] {
            let state = support::initial_state(app(head, vec![int("X"), int("Y")]), "SortProg");
            let stepped = run_steps(&side, "PARTIALSTEP", &state);
            assert!(
                stepped.adapted.leaves().iter().all(|leaf| leaf.feasibility
                    != kink_native::feasibility::LeafFeasibility::Unsat
                    && kink_native::bridge::discarded(leaf).is_none()),
                "{head}: a leaf is refuted"
            );
            let (bridged, mut backend) = bridged_for(&side, "PARTIALSTEP", &state, specs.clone());
            let rows = backend
                .with_solver(None, |definition, solver| {
                    let relations = BackendRelations::shared(
                        definition,
                        solver,
                        TestInitialState::of_test(&state),
                    );
                    Ok::<_, k_rust::backend::BackendError>(
                        bridged
                            .paths
                            .iter()
                            .map(|path| {
                                (
                                    path.events
                                        .iter()
                                        .map(|event| {
                                            (event.constructor.clone(), event.presence.clone())
                                        })
                                        .collect::<Vec<_>>(),
                                    relations.feasible(path, &y_is(0)),
                                    relations.feasible(path, &y_is(1)),
                                )
                            })
                            .collect::<Vec<_>>(),
                    )
                })
                .expect("relations");
            eprintln!("SO-09 (b) {head}: {rows:?}");
            if cfg!(feature = "z3") {
                let zero = || EventPresence::Conditional(y_is(0));
                let owise = (
                    vec![
                        ("toOther".to_owned(), EventPresence::Certain),
                        ("tick".to_owned(), zero()),
                        ("doneZero".to_owned(), zero()),
                    ],
                    Unknown,
                    Unknown,
                );
                let expected = if head == "Lblsame" {
                    // GAP K31: the owise path's condition is `Y = 0` itself (see above).
                    let owise = (
                        vec![
                            ("toOther".to_owned(), EventPresence::Certain),
                            ("tick".to_owned(), EventPresence::Certain),
                            ("doneZero".to_owned(), EventPresence::Certain),
                        ],
                        Sat,
                        Unsat,
                    );
                    vec![(Vec::new(), Unsat, Sat), owise]
                } else {
                    vec![(Vec::new(), Unknown, Unknown), owise]
                };
                assert_eq!(rows, expected, "{head}");
            } else {
                assert_eq!(rows, [(Vec::new(), Unknown, Unknown)], "{head}");
            }
            assert!(
                rows.iter()
                    .filter(|(events, ..)| events.len() > 1)
                    .all(|(_, at_zero, _)| *at_zero != Unsat),
                "{head}: the owise path's K instance is refuted"
            );
        }
    }

    #[test]
    #[ignore = "kink"]
    fn counter_by_two_is_one_pre_state_increment_and_no_whole_increment() {
        let z = || app("Lblz", vec![]);
        let s = |arg| app("Lbls", vec![arg]);
        let state = support::initial_state(app("Lblcounter", vec![z(), s(s(z()))]), "SortCounter");
        assert_eq!(
            event_presences(
                "counter_bytwo.k",
                "COUNTER'Unds'BYTWO",
                &state,
                step_support::counter(true)
            ),
            [Vec::new()],
        );
        assert_eq!(
            event_presences(
                "counter_bytwo.k",
                "COUNTER'Unds'BYTWO",
                &state,
                step_support::counter(false)
            ),
            [certain(&["increment"])],
        );
    }

    #[test]
    #[ignore = "kink"]
    fn function_residue_does_not_make_a_constant_event_absent() {
        let validator = cache::validator("residue.k");
        let side = validator.compile_baseline().expect("residue compiles");
        let state = support::initial_state(
            app(
                "Lblseq",
                vec![
                    app("Lblwrite", vec![app("Lblf", vec![support::int(1)])]),
                    app("Lblhalt", vec![]),
                ],
            ),
            "SortProg",
        );
        let spec = bare_spec(
            support::k_config(
                app(
                    "Lblseq",
                    vec![
                        app("Lblwrite", vec![support::int(1)]),
                        support::var("P", "SortProg"),
                    ],
                ),
                "SortProg",
                "R",
                "C",
            ),
            &[],
        );
        let paths = paths_for(&side, &side, "RESIDUE", &state, vec![spec]);
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].events.len(), 1);
        assert!(matches!(
            paths[0].events[0].presence,
            EventPresence::Undecided
        ));
    }

    /// A user sort hooked `STRING.String` holds UTF-8 strings: k-rust evaluates the STRING hooks
    /// at it and keeps two different strings apart (E-13), kink decides identity and clashes on
    /// valid UTF-8 values (`TERMINAL_VALUE_VERSION` v5), and invalid UTF-8 stays undecided.
    #[test]
    #[ignore = "kink"]
    fn hooked_string_sort_valid_utf8_is_decided_and_invalid_utf8_is_undecided() {
        let directory = std::env::temp_dir().join(format!(
            "so03-mystr-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        std::fs::create_dir(&directory).expect("temporary definition directory");
        let source = "module MYSTR-SYNTAX\n  imports INT-SYNTAX\n  imports STRING-SYNTAX\n  syntax MyStr [hook(STRING.String)]\n  syntax MyStr ::= r\"#mystr[0-9]+\" [token]\n  syntax MyStr ::= chrM(Int) [function, total, hook(STRING.chr), symbol(chrM)]\n                 | MyStr \"+M\" MyStr [function, total, hook(STRING.concat), symbol(concatM)]\n  syntax Bool ::= MyStr \"==M\" MyStr [function, total, hook(STRING.eq), symbol(eqM)]\n  syntax Prog ::= step(Int) [symbol(step)]\n                | done(MyStr, MyStr) [symbol(done)]\n                | verdict(Bool) [symbol(verdict)]\nendmodule\nmodule MYSTR\n  imports MYSTR-SYNTAX\n  imports INT\n  imports STRING\n  imports BOOL\n  configuration <k> .K </k>\n  rule [step]: step(0) => done(chrM(937), chrM(206) +M chrM(169))\n  rule [eqc]: step(1) => verdict(chrM(937) ==M (chrM(206) +M chrM(169)))\nendmodule\n";
        let source_path = directory.join("mystr.k");
        std::fs::write(&source_path, source).expect("definition source");
        let side = NativeValidator::bind(
            support::load_path(&source_path, "MYSTR"),
            CompileOptions::default(),
        )
        .compile_baseline()
        .expect("MyStr definition compiles");
        let state = support::initial_state(app("Lblstep", vec![support::int(0)]), "SortProg");
        let steps = run_steps(&side, "MYSTR", &state);
        let equality_state =
            support::initial_state(app("Lblstep", vec![support::int(1)]), "SortProg");
        let equality_steps = run_steps(&side, "MYSTR", &equality_state);
        // The sort's hook says what its values are: `MyStr [hook(STRING.String)]` is the finite
        // sequences of code points, one value per string and different strings different values
        // (kk:t405-hook-attribute D). k-rust reads the sort so since 599988d350 (FLOATBATCH,
        // d8946b7fab): the STRING readers key on the hook, so `chrM`, `+M` and `==M`, hooked
        // STRING.chr, concat and eq, are evaluated at MyStr as at String. `chrM(937)` is "Ω", one code point; `chrM(206) +M chrM(169)`
        // is "Î©", two code points, whose numbers are the bytes of Ω's UTF-8. Two different
        // strings: `done` holds two different values and `==M` is false.
        //
        // Finding E-13 (re-pin R0a) stays guarded. At 927b9ce6 the run reached `verdict(false)`
        // beside `done` payloads that were byte-equal for these two strings (the two-reading bug:
        // the code points 206, 169 read as the bytes of Ω). Each payload is pinned to its own
        // string's UTF-8 storage, the two differ, and the verdict is false and never true. From
        // 501f18b9 to 599988d350 k-rust left `chrM` unevaluated at MyStr and this test pinned the
        // absence of a verdict.
        let [_, done] = steps.states[0].as_slice() else {
            panic!("step(0) takes one step: {:?}", steps.states[0]);
        };
        let omega = "\u{03a9}".as_bytes();
        let two_points = "\u{00ce}\u{00a9}".as_bytes();
        assert_ne!(omega, two_points);
        assert!(contains_symbol(done, "Lbldone"));
        assert!(contains_domain_value(done, "SortMyStr", omega));
        assert!(contains_domain_value(done, "SortMyStr", two_points));
        let [_, verdict] = equality_steps.states[0].as_slice() else {
            panic!("step(1) takes one step: {:?}", equality_steps.states[0]);
        };
        assert!(contains_symbol(verdict, "Lblverdict"));
        assert!(contains_domain_value(verdict, "SortBool", b"false"));
        assert!(!contains_domain_value(verdict, "SortBool", b"true"));
        for name in ["LblchrM", "LblconcatM", "LbleqM"] {
            assert!(
                !contains_symbol(done, name) && !contains_symbol(verdict, name),
                "{name} is left unevaluated"
            );
        }
        // Valid UTF-8 values of a `STRING.String`-hooked sort have a trusted injective codec
        // (`TERMINAL_VALUE_VERSION` v5): `done("Ω", "Î©")` is provably distinct from `done(X, X)`
        // (`Absent`), equal UTF-8 values relate `Equal`, distinct UTF-8 values relate `Unequal`
        // (infeasible), and invalid UTF-8 bytes (`&[0xff]`) stay undecided / indeterminate.
        let path = paths_for(&side, &side, "MYSTR", &state, vec![]).remove(0);
        let spec = StepEventSpec {
            constructor: "probe".into(),
            pre: support::k_config(
                app("Lblstep", vec![support::var("N", "SortInt")]),
                "SortProg",
                "R",
                "C",
            ),
            post: Some(support::k_config(
                app(
                    "Lbldone",
                    vec![
                        support::var("X", "SortMyStr"),
                        support::var("X", "SortMyStr"),
                    ],
                ),
                "SortProg",
                "R2",
                "C2",
            )),
            payload: vec![],
        };
        let mut backend = Backend::new(
            &side.artifacts().definition_kore,
            "MYSTR",
            BackendOptions::default(),
        )
        .expect("backend");
        StepObservation::new(&mut backend, vec![spec.clone()]).expect("declaration validates");
        backend
            .with_solver(None, |definition, solver| {
                let decider =
                    ObservationDecider::new(definition, solver, TestInitialState::of_test(&state));
                assert!(matches!(
                    decider.classify_step(
                        &spec,
                        &steps.states[0][0],
                        Some(&steps.states[0][1]),
                        &path
                    ),
                    StepPresence::Absent
                ));
                let relations =
                    BackendRelations::shared(definition, solver, TestInitialState::of_test(&state));
                let value = custom_value("SortMyStr", &[206, 169]);
                assert_eq!(
                    relations.relate(&path, &[], &value, &value),
                    RelationDecision::Equal
                );
                assert!(matches!(
                    decider.classify_step(&bare_spec(value.clone(), &[]), &value, None, &path),
                    StepPresence::Certain(_)
                ));
                let other = custom_value("SortMyStr", &[195, 142, 194, 169]);
                assert_eq!(
                    relations.relate(&path, &[], &value, &other),
                    RelationDecision::Unequal
                );
                assert_eq!(
                    relations.feasible(
                        &path,
                        &[TermRelation {
                            left: value.clone(),
                            right: other,
                        }]
                    ),
                    Feasibility::Unsat
                );
                // Invalid UTF-8 bytes at `SortMyStr` still have no trusted codec.
                let invalid = custom_value("SortMyStr", &[0xff]);
                assert_eq!(
                    relations.relate(&path, &[], &invalid, &invalid),
                    RelationDecision::Indeterminate
                );
                assert_eq!(
                    relations.relate(&path, &[], &value, &invalid),
                    RelationDecision::Indeterminate
                );
                assert!(matches!(
                    decider.classify_step(&bare_spec(invalid.clone(), &[]), &invalid, None, &path),
                    StepPresence::Undecided
                ));
                assert_eq!(
                    relations.feasible(
                        &path,
                        &[TermRelation {
                            left: value.clone(),
                            right: invalid.clone(),
                        }]
                    ),
                    Feasibility::Unknown
                );
                assert!(decider.definition_independent(&value));
                assert!(!decider.definition_independent(&invalid));
                Ok::<_, k_rust::backend::BackendError>(())
            })
            .expect("decider");
        std::fs::remove_dir_all(directory).expect("remove temporary definition");
    }

    #[test]
    #[ignore = "kink"]
    fn identity_injection_declaration_is_refused() {
        let validator = cache::validator("subsort_steps.k");
        let side = validator
            .compile_baseline()
            .expect("subsort fixture compiles");
        let mut backend = Backend::new(
            &side.artifacts().definition_kore,
            "SUBSORT'Unds'STEPS",
            BackendOptions::default(),
        )
        .expect("backend");
        let identity = k_rust::kompile::initial_configuration::kore_application(
            "inj",
            vec![kore_sort("SortLarge"), kore_sort("SortLarge")],
            vec![support::var("X", "SortLarge")],
        );
        let spec = StepEventSpec {
            constructor: "probe".into(),
            pre: support::k_config(
                app("Lblstep", vec![support::var("X", "SortLarge")]),
                "SortProg",
                "R",
                "C",
            ),
            post: Some(support::k_config(
                app("Lbldone", vec![identity]),
                "SortProg",
                "R2",
                "C2",
            )),
            payload: vec![],
        };
        assert!(matches!(
            StepObservation::new(&mut backend, vec![spec]),
            Err(StepObservationError::VariableSort(_))
        ));
    }

    #[test]
    #[ignore = "kink"]
    fn ill_sorted_injection_constructor_heads_are_undecided() {
        let validator = cache::validator("subsort_steps.k");
        let side = validator
            .compile_baseline()
            .expect("subsort fixture compiles");
        let state = support::initial_state(app("Lblhalt", vec![]), "SortProg");
        let paths = paths_for(&side, &side, "SUBSORT'Unds'STEPS", &state, vec![]);
        let inj = |source: &str, target: &str, value| {
            k_rust::kompile::initial_configuration::kore_application(
                "inj",
                vec![kore_sort(source), kore_sort(target)],
                vec![value],
            )
        };
        let mut backend = Backend::new(
            &side.artifacts().definition_kore,
            "SUBSORT'Unds'STEPS",
            BackendOptions::default(),
        )
        .expect("backend");
        backend
            .with_solver(None, |definition, solver| {
                let decider =
                    ObservationDecider::new(definition, solver, TestInitialState::of_test(&state));
                for (pattern, subject) in [
                    (
                        inj("SortSmall", "SortKItem", support::var("X", "SortSmall")),
                        inj("SortLarge", "SortKItem", app("Lbla", vec![])),
                    ),
                    (
                        inj("SortLeft", "SortWide", support::var("X", "SortLeft")),
                        inj("SortRight", "SortWide", app("Lblt", vec![])),
                    ),
                    (
                        inj("SortLeft", "SortWide", app("Lblt", vec![])),
                        inj("SortRight", "SortWide", support::var("Y", "SortRight")),
                    ),
                ] {
                    assert!(matches!(
                        decider.classify_step(&bare_spec(pattern, &[]), &subject, None, &paths[0]),
                        StepPresence::Undecided
                    ));
                }
                Ok::<_, k_rust::backend::BackendError>(())
            })
            .expect("decider");
    }

    #[test]
    #[ignore = "kink"]
    fn injections_match_modulo_subsorts() {
        let validator = cache::validator("subsort_steps.k");
        let side = validator
            .compile_baseline()
            .expect("subsort fixture compiles");
        let small = app("Lbla", vec![]);
        let injection = k_rust::kompile::initial_configuration::kore_application(
            "inj",
            vec![kore_sort("SortSmall"), kore_sort("SortLarge")],
            vec![small],
        );
        let state = support::initial_state(app("Lblstep", vec![injection]), "SortProg");
        let pre = support::k_config(
            app("Lblstep", vec![support::var("X", "SortLarge")]),
            "SortProg",
            "R",
            "C",
        );
        let post = support::k_config(
            app("Lbldone", vec![support::var("X", "SortLarge")]),
            "SortProg",
            "R",
            "C2",
        );
        let paths = paths_for(
            &side,
            &side,
            "SUBSORT'Unds'STEPS",
            &state,
            vec![StepEventSpec {
                constructor: "subsorted".into(),
                pre,
                post: Some(post),
                payload: vec!["X".into()],
            }],
        );
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].events.len(), 1);
        assert!(matches!(
            paths[0].events[0].presence,
            EventPresence::Certain
        ));
        assert_eq!(paths[0].events[0].payload.len(), 1);

        let inj = |source: &str, target: &str, value| {
            k_rust::kompile::initial_configuration::kore_application(
                "inj",
                vec![kore_sort(source), kore_sort(target)],
                vec![value],
            )
        };
        let spec = |pre| StepEventSpec {
            constructor: "probe".into(),
            pre,
            post: None,
            payload: vec![],
        };
        let mut backend = Backend::new(
            &side.artifacts().definition_kore,
            "SUBSORT'Unds'STEPS",
            BackendOptions::default(),
        )
        .expect("backend");
        backend
            .with_solver(None, |definition, solver| {
                let decider =
                    ObservationDecider::new(definition, solver, TestInitialState::of_test(&state));
                let nested = inj(
                    "SortLarge",
                    "SortKItem",
                    inj("SortSmall", "SortLarge", app("Lbla", vec![])),
                );
                let collapsed = inj("SortSmall", "SortKItem", app("Lbla", vec![]));
                assert!(matches!(
                    decider.classify_step(&spec(nested), &collapsed, None, &paths[0]),
                    StepPresence::Certain(_)
                ));
                let other = inj("SortOther", "SortLarge", app("Lblb", vec![]));
                let small = inj("SortSmall", "SortLarge", app("Lbla", vec![]));
                assert!(matches!(
                    decider.classify_step(&spec(small), &other, None, &paths[0]),
                    StepPresence::Absent
                ));
                let unknown_small = inj("SortSmall", "SortLarge", support::var("X", "SortSmall"));
                let unknown_other = inj("SortOther", "SortLarge", support::var("Y", "SortOther"));
                assert!(matches!(
                    decider.classify_step(&spec(unknown_small), &unknown_other, None, &paths[0]),
                    StepPresence::Absent
                ));
                let left = inj("SortLeft", "SortWide", support::var("X", "SortLeft"));
                let right = inj("SortRight", "SortWide", support::var("Y", "SortRight"));
                assert!(matches!(
                    decider.classify_step(&spec(left.clone()), &right, None, &paths[0]),
                    StepPresence::Undecided
                ));
                let left_constructor = inj("SortLeft", "SortWide", app("Lbll", vec![]));
                let right = inj("SortRight", "SortWide", support::var("Y", "SortRight"));
                assert!(matches!(
                    decider.classify_step(&spec(left_constructor), &right, None, &paths[0]),
                    StepPresence::Absent
                ));
                let left = inj("SortLeft", "SortWide", support::var("X", "SortLeft"));
                let right_constructor = inj("SortRight", "SortWide", app("Lblr", vec![]));
                assert!(matches!(
                    decider.classify_step(&spec(left), &right_constructor, None, &paths[0]),
                    StepPresence::Absent
                ));
                let small = inj("SortSmall", "SortKItem", support::var("X", "SortSmall"));
                let larger_constructor = inj("SortLarge", "SortKItem", app("Lblc", vec![]));
                assert!(matches!(
                    decider.classify_step(
                        &spec(small.clone()),
                        &larger_constructor,
                        None,
                        &paths[0]
                    ),
                    StepPresence::Absent
                ));
                let larger_variable = inj("SortLarge", "SortKItem", support::var("Y", "SortLarge"));
                assert!(matches!(
                    decider.classify_step(&spec(small.clone()), &larger_variable, None, &paths[0]),
                    StepPresence::Conditional(_, _) | StepPresence::Undecided
                ));
                let larger_nested = inj(
                    "SortLarge",
                    "SortKItem",
                    inj("SortOther", "SortLarge", app("Lblb", vec![])),
                );
                assert!(matches!(
                    decider.classify_step(&spec(small), &larger_nested, None, &paths[0]),
                    StepPresence::Undecided
                ));
                Ok::<_, k_rust::backend::BackendError>(())
            })
            .expect("decider");
    }

    #[test]
    #[ignore = "kink"]
    fn label_swapped_copy_gives_identical_paths() {
        let validator = cache::validator("symmem.k");
        let baseline = validator.baseline();
        let operation = |label| {
            let at = TermRef::new(support::rule(baseline, label), [0, 0, 0]);
            let term = baseline.term(&at).expect("operation").clone();
            (at, term)
        };
        let (write_at, write_op) = operation("SYMMEM.write");
        let (load_at, load_op) = operation("SYMMEM.load");
        let patch = Patch::new(vec![
            Edit::ReplaceTerm {
                at: write_at,
                expected: write_op.clone(),
                replacement: load_op.clone(),
            },
            Edit::ReplaceTerm {
                at: load_at,
                expected: load_op,
                replacement: write_op,
            },
        ])
        .expect("swap patch");
        let original = validator.compile_baseline().expect("baseline");
        let swapped = validator.validate(&patch).expect("swapped mutant");
        let state = support::initial_state(symmem_program(), "SortProg");
        let specs = step_support::symmem(true);
        assert_eq!(
            paths_for(&original, &original, "SYMMEM", &state, specs.clone()),
            paths_for(&original, &swapped, "SYMMEM", &state, specs),
        );
    }

    #[test]
    #[ignore = "kink"]
    fn non_ascii_string_encodings_do_not_distinguish_equal_executions() {
        let (baseline, baseline_directory) = string_definition("chrChar(195) +String chrChar(169)");
        let (mutant, mutant_directory) = string_definition("\"Ã©\"");
        let state = support::initial_state(app("Lblstep", vec![support::int(0)]), "SortProg");
        let spec = StepEventSpec {
            constructor: "probe".into(),
            pre: support::k_config(
                app("Lblstep", vec![support::var("N", "SortInt")]),
                "SortProg",
                "R",
                "C",
            ),
            post: Some(support::k_config(
                app("Lbldone", vec![string_value("Ã©".as_bytes())]),
                "SortProg",
                "R2",
                "C2",
            )),
            payload: vec![],
        };
        let mut backend = Backend::new(
            &baseline.artifacts().definition_kore,
            "STRINGS",
            BackendOptions::default(),
        )
        .expect("backend");
        assert!(StepObservation::new(&mut backend, vec![spec.clone()]).is_ok());
        let invalid_spec = StepEventSpec {
            post: Some(support::k_config(
                app("Lbldone", vec![string_value(&[0xff])]),
                "SortProg",
                "R2",
                "C2",
            )),
            ..spec.clone()
        };
        assert!(matches!(
            StepObservation::new(&mut backend, vec![invalid_spec]),
            Err(StepObservationError::NonCanonicalValue(_))
        ));
        let baseline_steps = run_steps(&baseline, "STRINGS", &state);
        let mutant_steps = run_steps(&mutant, "STRINGS", &state);
        let path = paths_for(&baseline, &baseline, "STRINGS", &state, vec![]).remove(0);
        backend
            .with_solver(None, |definition, solver| {
                let decider =
                    ObservationDecider::new(definition, solver, TestInitialState::of_test(&state));
                assert!(decider.definition_independent(&string_value("é".as_bytes())));
                assert!(decider.definition_independent(&string_value("Ã©".as_bytes())));
                assert!(decider.definition_independent(&string_value("变量".as_bytes())));
                assert!(decider.definition_independent(&string_value(b"abc")));
                assert!(!decider.definition_independent(&string_value(&[0xff])));
                // Both `chrChar(195) +String chrChar(169)` and `"Ã©"` produce the same valid UTF-8
                // string `"Ã©"`, so both match `spec` cleanly.
                assert!(matches!(
                    decider.classify_step(
                        &spec,
                        &baseline_steps.states[0][0],
                        Some(&baseline_steps.states[0][1]),
                        &path,
                    ),
                    StepPresence::Certain(_)
                ));
                assert!(matches!(
                    decider.classify_step(
                        &spec,
                        &mutant_steps.states[0][0],
                        Some(&mutant_steps.states[0][1]),
                        &path,
                    ),
                    StepPresence::Certain(_)
                ));
                // Invalid UTF-8 bytes stay undecided.
                assert!(matches!(
                    decider.classify_step(
                        &bare_spec(string_value(&[0xff]), &[]),
                        &string_value(&[0xff]),
                        None,
                        &path,
                    ),
                    StepPresence::Undecided
                ));
                assert!(matches!(
                    decider.classify_step(
                        &bare_spec(string_value("é".as_bytes()), &[]),
                        &string_value("Ã©".as_bytes()),
                        None,
                        &path,
                    ),
                    StepPresence::Absent
                ));
                assert!(matches!(
                    decider.classify_step(
                        &bare_spec(string_value(b"a"), &[]),
                        &string_value(b"b"),
                        None,
                        &path,
                    ),
                    StepPresence::Absent
                ));
                Ok::<_, k_rust::backend::BackendError>(())
            })
            .expect("decider");
        std::fs::remove_dir_all(baseline_directory).expect("remove baseline definition");
        std::fs::remove_dir_all(mutant_directory).expect("remove mutant definition");
    }

    #[test]
    #[ignore = "kink"]
    fn release_after_load_separates_whole_and_pre_state_events() {
        let state = support::initial_state(symmem_program(), "SortProg");
        assert_eq!(
            event_presences(
                "symmem_release.k",
                "SYMMEM'Unds'RELEASE",
                &state,
                step_support::symmem(true),
            ),
            [certain(&["memoryFree", "memoryFree"])],
        );
        assert_eq!(
            event_presences(
                "symmem_release.k",
                "SYMMEM'Unds'RELEASE",
                &state,
                step_support::symmem(false),
            ),
            [certain(&[
                "memoryWrite",
                "memoryFree",
                "memoryLoad",
                "memoryFree"
            ])],
        );
    }

    #[test]
    #[ignore = "kink"]
    fn same_priority_twin_gives_identical_paths() {
        let validator = cache::validator("guardedmem.k");
        let baseline = validator.baseline();
        let write = support::rule(baseline, "GUARDEDMEM.write");
        let mut twin = baseline.sentence(&write).expect("write rule").clone();
        for key in [
            AttributeKey::Label,
            AttributeKey::UniqueId,
            AttributeKey::Origin,
            AttributeKey::Location,
            AttributeKey::Source,
            AttributeKey::SourceId,
            AttributeKey::SentenceStartOffset,
            AttributeKey::SentenceEndOffset,
            AttributeKey::ContentStartLine,
            AttributeKey::ContentStartColumn,
            AttributeKey::ContentStartOffset,
        ] {
            twin.attributes_mut().remove(key.as_str());
        }
        if let k_rust::definition::Sentence::Rule { requires, .. } = &mut twin {
            let address = baseline
                .term(&TermRef::new(write.clone(), [0, 0, 0, 0, 0]))
                .expect("address")
                .clone();
            *requires = Term::apply(
                "_<=Int_",
                vec![
                    Term::Token {
                        token: "0".into(),
                        sort: KastSort::new("Int"),
                    },
                    address,
                ],
            );
        } else {
            panic!("write is a rule");
        }
        let patch = Patch::new(vec![Edit::InsertSentence {
            position: InsertPosition::After(write),
            ordinal: 0,
            sentence: twin,
        }])
        .expect("twin patch");
        let original = validator.compile_baseline().expect("baseline");
        let mutant = validator.validate(&patch).expect("twin compiles");
        for address in [0, 1] {
            let state = support::initial_state(
                app(
                    "Lblseq",
                    vec![
                        app(
                            "Lblwrite",
                            vec![app("Lbladdr", vec![support::int(address)]), support::int(5)],
                        ),
                        app("Lblhalt", vec![]),
                    ],
                ),
                "SortProg",
            );
            let specs = step_support::guardedmem(true);
            assert_eq!(
                run_steps(&original, "GUARDEDMEM", &state)
                    .adapted
                    .leaves()
                    .len(),
                1,
                "baseline raw leaf count at address={address}",
            );
            assert_eq!(
                run_steps(&mutant, "GUARDEDMEM", &state)
                    .adapted
                    .leaves()
                    .len(),
                2,
                "twin raw leaf count at address={address}",
            );
            assert_eq!(
                paths_for(&original, &original, "GUARDEDMEM", &state, specs.clone()),
                paths_for(&original, &mutant, "GUARDEDMEM", &state, specs),
                "address={address}",
            );
            assert_eq!(
                paths_for(
                    &original,
                    &mutant,
                    "GUARDEDMEM",
                    &state,
                    step_support::guardedmem(true)
                )
                .len(),
                1,
                "equal twin leaves merge",
            );
        }
    }

    #[test]
    #[ignore = "kink"]
    fn shared_string_relations_decide_utf8_clashes_and_refuse_invalid_utf8() {
        let (side, directory) = string_definition("\"a\"");
        let mut backend = Backend::new(
            &side.artifacts().definition_kore,
            "STRINGS",
            BackendOptions::default(),
        )
        .expect("backend");
        let state = support::initial_state(app("Lblstep", vec![support::int(0)]), "SortProg");
        let path = paths_for(&side, &side, "STRINGS", &state, vec![]).remove(0);
        backend
            .with_solver(None, |definition, solver| {
                let relations =
                    BackendRelations::shared(definition, solver, TestInitialState::of_test(&state));
                // Distinct valid UTF-8 `SortString` values are provably unequal (`Unsat`).
                for (left, right) in [
                    (string_value("é".as_bytes()), string_value("Ã©".as_bytes())),
                    (string_value(b"a"), string_value("é".as_bytes())),
                    (string_value("é".as_bytes()), string_value("变量".as_bytes())),
                ] {
                    assert_eq!(
                        relations.relate(&path, &[], &left, &right),
                        RelationDecision::Unequal
                    );
                    assert_eq!(
                        relations.feasible(&path, &[TermRelation { left, right }]),
                        Feasibility::Unsat
                    );
                }
                assert_eq!(
                    relations.relate(
                        &path,
                        &[],
                        &string_value("é".as_bytes()),
                        &string_value(&[195, 169]),
                    ),
                    RelationDecision::Equal
                );
                // Invalid UTF-8 bytes stay indeterminate.
                for (left, right) in [
                    (string_value(&[0xff]), string_value("é".as_bytes())),
                    (string_value(&[0xff]), string_value(&[0xff])),
                    (string_value(b"a"), string_value(&[0xff])),
                ] {
                    assert_eq!(
                        relations.relate(&path, &[], &left, &right),
                        RelationDecision::Indeterminate
                    );
                    assert_ne!(
                        relations.feasible(&path, &[TermRelation { left, right }]),
                        Feasibility::Unsat
                    );
                }
                assert_eq!(
                    relations.relate(&path, &[], &string_value(b"a"), &string_value(b"b")),
                    RelationDecision::Unequal
                );
                Ok::<_, k_rust::backend::BackendError>(())
            })
            .expect("relations");
        std::fs::remove_dir_all(directory).expect("remove temporary definition");
    }

    #[test]
    #[ignore = "kink"]
    fn unknown_domain_codec_blocks_identity() {
        let (side, directory) = string_definition("\"a\"");
        let mut backend = Backend::new(
            &side.artifacts().definition_kore,
            "STRINGS",
            BackendOptions::default(),
        )
        .expect("backend");
        let state = support::initial_state(app("Lblstep", vec![support::int(0)]), "SortProg");
        let path = paths_for(&side, &side, "STRINGS", &state, vec![]).remove(0);
        backend
            .with_solver(None, |definition, solver| {
                let decider =
                    ObservationDecider::new(definition, solver, TestInitialState::of_test(&state));
                let spec = StepEventSpec {
                    constructor: "probe".into(),
                    pre: support::var("X", "SortGeneratedTopCell"),
                    post: Some(support::var("X", "SortGeneratedTopCell")),
                    payload: vec![],
                };
                assert_eq!(
                    definition
                        .sorts()
                        .get("SortFloat")
                        .and_then(|info| info.hook.as_deref()),
                    Some("FLOAT.Float")
                );
                for value in [
                    custom_value("SortFloat", b"1.0"),
                    custom_value("SortInt", b"01"),
                    custom_value("SortInt", b"+1"),
                    custom_value("SortInt", b"-0"),
                ] {
                    assert!(matches!(
                        decider.classify_step(&spec, &value, Some(&value), &path),
                        StepPresence::Undecided
                    ));
                    assert_eq!(
                        BackendRelations::shared(
                            definition,
                            solver,
                            TestInitialState::of_test(&state)
                        )
                        .relate(&path, &[], &value, &value),
                        RelationDecision::Indeterminate
                    );
                }
                Ok::<_, k_rust::backend::BackendError>(())
            })
            .expect("decider");
        std::fs::remove_dir_all(directory).expect("remove temporary definition");
    }

    #[test]
    #[ignore = "kink"]
    fn unvalidated_identity_injections_are_undecided() {
        let validator = cache::validator("subsort_steps.k");
        let side = validator
            .compile_baseline()
            .expect("subsort fixture compiles");
        let inj = |source: &str, target: &str, value| {
            k_rust::kompile::initial_configuration::kore_application(
                "inj",
                vec![kore_sort(source), kore_sort(target)],
                vec![value],
            )
        };
        let spec = StepEventSpec {
            constructor: "probe".into(),
            pre: support::k_config(
                app("Lblstep", vec![support::var("X", "SortLarge")]),
                "SortProg",
                "R",
                "C",
            ),
            post: Some(support::k_config(
                app(
                    "Lbldone",
                    vec![inj(
                        "SortLarge",
                        "SortLarge",
                        support::var("X", "SortLarge"),
                    )],
                ),
                "SortProg",
                "R2",
                "C2",
            )),
            payload: vec![],
        };
        for argument in [
            support::var("Y", "SortLarge"),
            inj("SortSmall", "SortLarge", app("Lbla", vec![])),
            inj("SortOther", "SortLarge", app("Lblb", vec![])),
        ] {
            let state = support::initial_state(app("Lblstep", vec![argument]), "SortProg");
            let stepped = run_steps(&side, "SUBSORT'Unds'STEPS", &state);
            let paths = paths_for(&side, &side, "SUBSORT'Unds'STEPS", &state, vec![]);
            let mut backend = Backend::new(
                &side.artifacts().definition_kore,
                "SUBSORT'Unds'STEPS",
                BackendOptions::default(),
            )
            .expect("backend");
            backend
                .with_solver(None, |definition, solver| {
                    let decider = ObservationDecider::new(
                        definition,
                        solver,
                        TestInitialState::of_test(&state),
                    );
                    assert!(matches!(
                        decider.classify_step(
                            &spec,
                            &stepped.states[0][0],
                            Some(&stepped.states[0][1]),
                            &paths[0],
                        ),
                        StepPresence::Undecided
                    ));
                    let identity = inj("SortLarge", "SortLarge", support::var("Y", "SortLarge"));
                    assert!(matches!(
                        decider.classify_step(
                            &bare_spec(identity.clone(), &[]),
                            &identity,
                            None,
                            &paths[0]
                        ),
                        StepPresence::Undecided
                    ));
                    assert!(matches!(
                        decider.classify_step(
                            &bare_spec(inj("SortSmall", "SortLarge", app("Lbla", vec![])), &[]),
                            &identity,
                            None,
                            &paths[0],
                        ),
                        StepPresence::Undecided
                    ));
                    Ok::<_, k_rust::backend::BackendError>(())
                })
                .expect("decider");
        }
    }
}
