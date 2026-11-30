//! A definition's load records the readings of KCore's open parameters its theory rests on
//! (`BackendDefinition::load_readings`), and every default-mode run over it takes them before
//! its first step: an execution's and a search's leaves, a proof's and a request's readings
//! (`open_point::take_load_readings`). A strict run stops at each step that rests on the reading
//! (`open_point::rests_on_load_reading`), and only there.
//!
//! Two of them only withhold: `kk:t464-total-attribute-alone#states-nothing` and
//! `kk:t493-injective-attribute-alone#attribute-only`, the weakest readings krust takes of
//! `total{}()` read alone and of `injective{}()` on a symbol nothing else gives exactly one value,
//! in the row's scope: a symbol written without `function{}()`, or with `anywhere{}()` (a partial
//! anywhere function included; ruling a8, 2026-11-28). They are recorded and folded into default
//! runs,
//! and no run stops at them (orchestrator ruling 2026-11-27); the tests at the end cover them.
//!
//! The load records no reading of `kk:t397-functional-attribute-alone`: where a symbol's one
//! value rests on `functional{}()` alone, the step that uses it records `functional-axiom`, and
//! a strict run stops there (a8 ruling 2026-11-28); the last tests cover it.
//!
//! The reading a step rests on is `kk:t491-anywhere-production-value#is-value`: an irreducible
//! application of a `value-production` head whose definedness no written sentence states is
//! defined (`BackendDefinition::irreducible_application_is_defined`), which the load's discharge
//! of rewrite-rule definedness and every run's `\ceil` decisions read. Its source is the
//! catalogue entry `kk:t491-anywhere-production-value`, whose registry row decides it as the
//! default.
//!
//! The fixture's `vp` is such a head: plain (`anywhere` alone, `kk:t490`), and, in one row, with
//! the attributes krust's Rust target writes (`function` beside the marker). Both are what krust's
//! from-source frontend emits in place of a functional axiom (`value-production`). That emission is
//! a translation mutant of kompile's, which writes `functional` and the axiom (KK-ANYWHERE-VALUE,
//! krust-frontend-value-production-follows-t491), not the ruled translation; these tests cover
//! how the backend reads it. The contrast is the same definition with `vp` declared `anywhere`
//! only, which states nothing of its irreducible applications and records nothing.

use k_rust_backend::{
    definition::BackendDefinition,
    open_point::{
        NamedReadings, OpenPoint, Parameter, ParameterReading, ReadingMode, RequestAnswer,
        read_request,
    },
    proof::{
        ProofIndeterminateReason, ProofLeafOutcome, ProofOptions, ProofResult, ProofStatus,
        prove_claim,
    },
    rewrite::{ExecutionLeaf, ExecutionOptions, HaltReason, IndeterminateReason, Pattern},
    rule::Predicate,
    search::{
        IncompleteSearch, PatternPathSearchResult, PatternSearchResult, SearchOptions,
        search_graph, search_pattern, search_pattern_paths,
    },
    simplify::SimplificationOptions,
    smt::NoSolver,
};
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::support::internal_term;

/// The attributes of the plain value production `vp`: `anywhere` without `function` or
/// `functional`, whose definedness no sentence states.
const PLAIN_VALUE_PRODUCTION: &str = "anywhere{}(), value-production{}()";

/// The attributes krust's Rust target writes for a value production it withholds `functional`
/// from (`kompile::module_to_kore`): `function` beside the marker, which keeps the head an
/// equation head whose definedness no sentence states.
const EMITTED_VALUE_PRODUCTION: &str = "function{}(), anywhere{}(), value-production{}()";

/// The contrast: `vp` an anywhere head without the marker.
const ANYWHERE_ONLY: &str = "anywhere{}()";

/// The reading the load of a definition with a plain value production records.
const IS_VALUE: ParameterReading = ParameterReading {
    parameter: "anywhere-production-value",
    reading: "is-value",
};

/// The reading a default-mode step takes of `rule-blocks-with-undefined-result`
/// (kk:t03-applied-rule-blocks) where its rule's right-hand side may have no value: over the
/// contrast, `go`'s `vp(s(z))`, whose definedness nothing states, so the step's sub-case where
/// it has none is not shown empty, and its instances are no final configuration under
/// `applied-blocks` though they are under `undefined-rhs-does-not-block`. It is no load
/// reading.
const APPLIED_BLOCKS: ParameterReading = ParameterReading {
    parameter: "rule-blocks-with-undefined-result",
    reading: "applied-blocks",
};

/// `vp`, declared with `attributes`, has the one anywhere equation `vp(z) = m(z)`, which the
/// critical-pair check leaves untainted; the rule `go` rewrites `start` to the irreducible
/// `vp(s(z))`, and the claim `go-claim` states that `start` reaches it. The rule `other`
/// rewrites `begin` to the constructor term `m(z)`: its definedness rests on no reading, and a
/// run from `begin` never meets `vp`. The rule `late` rewrites `hold(X)` to `vp(X)`, which the
/// equation reduces at `X = z`, so the load cannot discharge it and it keeps its obligation for
/// run time, where its instance at `hold(s(z))` is the irreducible `vp(s(z))`.
fn definition(attributes: &str) -> BackendDefinition {
    let source = format!(
        r#"[]
module MAIN
  sort SortNat{{}} []
  sort SortS{{}} []
  symbol z{{}}() : SortNat{{}} [constructor{{}}()]
  symbol s{{}}(SortNat{{}}) : SortNat{{}} [constructor{{}}()]
  symbol m{{}}(SortNat{{}}) : SortS{{}} [constructor{{}}()]
  symbol start{{}}() : SortS{{}} [constructor{{}}()]
  symbol begin{{}}() : SortS{{}} [constructor{{}}()]
  symbol hold{{}}(SortNat{{}}) : SortS{{}} [constructor{{}}()]
  symbol vp{{}}(SortNat{{}}) : SortS{{}} [{attributes}]
  alias weakAlwaysFinally{{S}}(S) : S where weakAlwaysFinally{{S}}(@X:S) := @X:S []
  axiom{{R}} \implies{{R}}(
    \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortNat{{}}, R}}(X0:SortNat{{}}, z{{}}()), \top{{R}}())),
    \equals{{SortS{{}}, R}}(vp{{}}(X0:SortNat{{}}), \and{{SortS{{}}}}(m{{}}(z{{}}()), \top{{SortS{{}}}}()))
  ) [anywhere{{}}()]
  axiom{{}} \rewrites{{SortS{{}}}}(
    \and{{SortS{{}}}}(start{{}}(), \top{{SortS{{}}}}()),
    \and{{SortS{{}}}}(vp{{}}(s{{}}(z{{}}())), \top{{SortS{{}}}}())
  ) [label{{}}("go")]
  axiom{{}} \rewrites{{SortS{{}}}}(
    \and{{SortS{{}}}}(begin{{}}(), \top{{SortS{{}}}}()),
    \and{{SortS{{}}}}(m{{}}(z{{}}()), \top{{SortS{{}}}}())
  ) [label{{}}("other")]
  axiom{{}} \rewrites{{SortS{{}}}}(
    \and{{SortS{{}}}}(hold{{}}(X:SortNat{{}}), \top{{SortS{{}}}}()),
    \and{{SortS{{}}}}(vp{{}}(X:SortNat{{}}), \top{{SortS{{}}}}())
  ) [label{{}}("late")]
  claim{{}} \implies{{SortS{{}}}}(
    \and{{SortS{{}}}}(start{{}}(), \top{{SortS{{}}}}()),
    weakAlwaysFinally{{SortS{{}}}}(vp{{}}(s{{}}(z{{}}())))
  ) [label{{}}("go-claim")]
endmodule []"#
    );
    let syntax = parse_definition(&source).expect("the fixture parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the fixture internalizes")
}

/// A reading's full id, `<entry>#<reading>`, the spelling KCore's registry writes it in.
fn id(reading: &ParameterReading) -> String {
    let parameter = Parameter::named(reading.parameter).expect("a registry parameter");
    format!("{}#{}", parameter.entry, reading.reading)
}

/// The pattern of the ground term `subject`, written in KORE.
fn from(definition: &BackendDefinition, subject: &str) -> Pattern {
    Pattern {
        term: internal_term(definition, subject),
        constraints: Vec::new(),
    }
}

fn start(definition: &BackendDefinition) -> Pattern {
    from(definition, "start{}()")
}

/// The leaves of the run of `definition` from `subject` in `mode`.
fn leaves_from(
    definition: &BackendDefinition,
    subject: &str,
    mode: ReadingMode,
) -> Vec<ExecutionLeaf> {
    leaves_naming(definition, subject, mode, NamedReadings::default())
}

/// [`leaves_from`] naming `named`.
fn leaves_naming(
    definition: &BackendDefinition,
    subject: &str,
    mode: ReadingMode,
    named: NamedReadings,
) -> Vec<ExecutionLeaf> {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        from(definition, subject),
        ExecutionOptions {
            reading_mode: mode,
            named_readings: named,
            ..ExecutionOptions::default()
        },
        &NoSolver,
    )
    .leaves
}

/// What a run in `mode` names so that it takes a step to a successor these fixtures'
/// constructors write: every step here writes a constructor (declared `constructor{}()`, a
/// one-value sentence written or not), so the successor's count (t400) rests on
/// kk:t400-ctor-functional's [`ONE_VALUE`]. A default-mode run records it; a strict run that
/// pins a later end names it (and lists it), while one that pins a stop names nothing.
fn step_count(mode: ReadingMode) -> NamedReadings {
    match mode {
        ReadingMode::Strict => {
            NamedReadings::from_ids(&["kk:t400-ctor-functional#one-value"]).expect("named")
        }
        _ => NamedReadings::default(),
    }
}

/// The one leaf of the run of `definition` from `subject` in `mode`, naming [`step_count`].
fn stepped_from(definition: &BackendDefinition, subject: &str, mode: ReadingMode) -> ExecutionLeaf {
    let leaves = leaves_naming(definition, subject, mode, step_count(mode));
    let [leaf] = <[ExecutionLeaf; 1]>::try_from(leaves.clone())
        .unwrap_or_else(|_| panic!("{mode:?}: one leaf: {leaves:#?}"));
    leaf
}

/// The leaves of the run of `definition` from `start` in `mode`.
fn leaves(definition: &BackendDefinition, mode: ReadingMode) -> Vec<ExecutionLeaf> {
    leaves_from(definition, "start{}()", mode)
}

/// The one leaf of the run of `definition` from `subject` in `mode`.
fn run_from(definition: &BackendDefinition, subject: &str, mode: ReadingMode) -> ExecutionLeaf {
    let leaves = leaves_from(definition, subject, mode);
    let [leaf] = <[ExecutionLeaf; 1]>::try_from(leaves.clone())
        .unwrap_or_else(|_| panic!("{mode:?}: one leaf: {leaves:#?}"));
    leaf
}

/// The one leaf of the run of `definition` from `start` in `mode`.
fn run(definition: &BackendDefinition, mode: ReadingMode) -> ExecutionLeaf {
    run_from(definition, "start{}()", mode)
}

/// The rule ids of `leaf`'s trace, in order.
fn trace(leaf: &ExecutionLeaf) -> Vec<&str> {
    leaf.trace
        .iter()
        .map(|entry| entry.unique_id.as_str())
        .collect()
}

fn prove(definition: &BackendDefinition, mode: ReadingMode) -> ProofResult {
    let claim = definition
        .reachability_claims()
        .iter()
        .find(|claim| claim.attributes.label.as_deref() == Some("go-claim"))
        .expect("the claim exists");
    prove_claim(
        definition,
        claim,
        &[],
        ProofOptions {
            reading_mode: mode,
            ..ProofOptions::default()
        },
        &NoSolver,
    )
    .expect("the proof runs")
}

/// Whether the load discharged the definedness of the rule `go`.
fn go_is_discharged(definition: &BackendDefinition) -> bool {
    definition
        .rewrite_theory()
        .values()
        .flat_map(|groups| groups.values().flatten())
        .filter(|rule| rule.rule.attributes.unique_id == "go")
        .all(|rule| rule.rule.computed_attributes.definedness_discharged)
}

/// The ids of the rules whose discharge the load marks as resting on
/// `kk:t491-anywhere-production-value#is-value`, sorted.
fn rested_rules(definition: &BackendDefinition) -> Vec<String> {
    let mut rested = definition
        .rewrite_theory()
        .values()
        .flat_map(|groups| groups.values().flatten())
        .filter(|rule| {
            rule.rule
                .computed_attributes
                .discharge_rests_on_production_value
        })
        .map(|rule| rule.rule.attributes.unique_id.clone())
        .collect::<Vec<_>>();
    rested.sort();
    rested.dedup();
    rested
}

/// The load of a definition with a plain value production records
/// `kk:t491-anywhere-production-value#is-value`, once, and its discharge rests on it: the
/// definedness of `go`, whose right-hand side is the irreducible `vp(s(z))`, is discharged. The
/// same definition with `vp` declared `anywhere` alone records nothing, and `go` keeps its
/// obligation there.
#[test]
fn a_plain_value_production_head_is_recorded_on_the_load_and_its_contrast_is_not() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    assert_eq!(marked.load_readings(), [IS_VALUE]);
    assert_eq!(
        marked.load_readings().iter().map(id).collect::<Vec<_>>(),
        ["kk:t491-anywhere-production-value#is-value"]
    );
    assert!(go_is_discharged(&marked));
    // The discharge of `go` rested on the reading, and the load marks it so; `other`'s did not.
    assert_eq!(rested_rules(&marked), ["go"]);
    let emitted = definition(EMITTED_VALUE_PRODUCTION);
    assert_eq!(emitted.load_readings(), [IS_VALUE]);
    assert!(go_is_discharged(&emitted));
    assert_eq!(rested_rules(&emitted), ["go"]);
    let plain = definition(ANYWHERE_ONLY);
    assert_eq!(plain.load_readings(), []);
    assert!(!go_is_discharged(&plain));
    assert_eq!(rested_rules(&plain), Vec::<String>::new());
}

/// A default-mode run over the marked definition carries the reading on its leaf, which is the
/// irreducible `vp(s(z))` reached by `go` (whose definedness the load discharged under the
/// reading); a search's state and record, a proof's readings and a request's readings carry it
/// too. Over the contrast none of them carries it: they carry no reading but the step's own
/// [`APPLIED_BLOCKS`], where the step rests on it. Each step by `go` writes the constructors `s`
/// and `z`, so its successor's count (t400) rests on [`ONE_VALUE`], which every run that takes
/// it records beside the load's reading.
#[test]
fn every_run_over_the_definition_takes_its_load_readings() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    let plain = definition(ANYWHERE_ONLY);

    let leaf = run(&marked, ReadingMode::Default);
    assert_eq!(leaf.readings(), [IS_VALUE, ONE_VALUE], "{leaf:#?}");
    assert_eq!(
        leaf.pattern.term,
        internal_term(&marked, "vp{}(s{}(z{}()))"),
        "{leaf:#?}"
    );
    let unmarked = leaves(&plain, ReadingMode::Default);
    assert!(
        !unmarked.is_empty()
            && unmarked
                .iter()
                .all(|leaf| leaf.readings() == [ONE_VALUE, APPLIED_BLOCKS]),
        "{unmarked:#?}"
    );

    // The search reaches `vp(s(z))` and cannot refute `go`'s match there without a solver (a
    // plain head is not free, `kk:t490`), so it reports the state as indeterminate; that state
    // carries the reading, as does the search's record.
    let searched = search_graph(&marked, start(&marked), SearchOptions::default());
    assert_eq!(searched.readings, [IS_VALUE, ONE_VALUE], "{searched:#?}");
    let reported = searched
        .states
        .iter()
        .chain(searched.incomplete.iter().filter_map(|entry| match entry {
            IncompleteSearch::Indeterminate { state, .. } => Some(state),
            _ => None,
        }))
        .collect::<Vec<_>>();
    assert!(
        !reported.is_empty()
            && reported
                .iter()
                .all(|state| state.readings() == [IS_VALUE, ONE_VALUE]),
        "{searched:#?}"
    );
    let searched = search_graph(&plain, start(&plain), SearchOptions::default());
    assert_eq!(
        searched.readings,
        [ONE_VALUE, APPLIED_BLOCKS],
        "{searched:#?}"
    );

    assert_eq!(prove(&marked, ReadingMode::Default).readings, [IS_VALUE]);
    assert_eq!(prove(&plain, ReadingMode::Default).readings, []);

    let request = |definition: &BackendDefinition| {
        let subject = internal_term(definition, "vp{}(s{}(z{}()))");
        read_request(ReadingMode::Default, definition, &[], || {
            crate::support::unstopped::simplify(
                definition,
                &subject,
                SimplificationOptions::default(),
            )
            .map(|simplified| simplified.term)
            .is_ok()
        })
    };
    assert_eq!(
        request(&marked),
        RequestAnswer::Answered {
            value: true,
            readings: vec![IS_VALUE],
        }
    );
    assert_eq!(
        request(&plain),
        RequestAnswer::Answered {
            value: true,
            readings: vec![],
        }
    );
}

/// Strict mode takes no reading of the definition's load, and a step that rests on it halts
/// `open(anywhere-production-value)`: the step by `go`, whose definedness the load discharged
/// through `is-value`, is the run's halt, on `start`, naming `go` and the parameter. A strict run
/// from `begin` steps by `other`, whose discharge rested on nothing, and ends on `m(z)` without
/// an open point. A default run from `start` steps by `go` and records the reading.
#[test]
fn a_strict_step_by_a_rule_discharged_through_the_reading_halts_naming_it() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    let strict = run(&marked, ReadingMode::Strict);
    assert_eq!(strict.readings(), [], "{strict:#?}");
    assert_eq!(strict.pattern, start(&marked), "{strict:#?}");
    assert_eq!(trace(&strict), Vec::<&str>::new(), "{strict:#?}");
    assert!(
        matches!(
            &strict.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, point })
                if rule_id == "go" && *point == OpenPoint::ANYWHERE_PRODUCTION_VALUE
        ),
        "{strict:#?}"
    );

    // The contrast: the same definition, a strict run that meets no step resting on the reading.
    // The step by `other` writes `m(z)`, whose count rests on `one-value` (t400), which the run
    // names and lists.
    let avoiding = stepped_from(&marked, "begin{}()", ReadingMode::Strict);
    assert_eq!(avoiding.readings(), [ONE_VALUE], "{avoiding:#?}");
    assert_eq!(trace(&avoiding), ["other"], "{avoiding:#?}");
    assert_eq!(
        avoiding.pattern.term,
        internal_term(&marked, "m{}(z{}())"),
        "{avoiding:#?}"
    );
    assert!(
        !matches!(
            &avoiding.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { .. })
        ),
        "{avoiding:#?}"
    );

    let default = run(&marked, ReadingMode::Default);
    assert_eq!(default.readings(), [IS_VALUE, ONE_VALUE], "{default:#?}");
    assert_eq!(trace(&default), ["go"], "{default:#?}");

    // The strict proof of `go-claim` never steps: without a solver, whether `start` implies the
    // destination `vp(s(z))` is undecided (a plain head is not free, `kk:t490`), and that is its
    // one leaf, before any step by `go`. It takes no reading.
    let strict_proof = prove(&marked, ReadingMode::Strict);
    assert_eq!(strict_proof.readings, [], "{strict_proof:#?}");
    assert_eq!(
        strict_proof.status,
        ProofStatus::Indeterminate,
        "{strict_proof:#?}"
    );
    assert!(
        matches!(
            strict_proof.leaves.as_slice(),
            [leaf] if leaf.outcome
                == ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Implication)
                && leaf.trace.is_empty()
        ),
        "{strict_proof:#?}"
    );
}

/// A run-time use of the discharge rests on the reading too: `late` keeps its obligation, and
/// its instance at `hold(s(z))` builds the irreducible `vp(s(z))`, whose definedness the step
/// decides through `irreducible_application_is_defined`. A strict run halts there naming `late`
/// and the parameter; a default run steps by `late` to `vp(s(z))` and records the reading.
#[test]
fn a_strict_run_time_use_of_the_discharge_halts_naming_the_parameter() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    assert_eq!(rested_rules(&marked), ["go"]);
    let strict = run_from(&marked, "hold{}(s{}(z{}()))", ReadingMode::Strict);
    assert_eq!(strict.readings(), [], "{strict:#?}");
    assert_eq!(trace(&strict), Vec::<&str>::new(), "{strict:#?}");
    assert!(
        matches!(
            &strict.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, point })
                if rule_id == "late" && *point == OpenPoint::ANYWHERE_PRODUCTION_VALUE
        ),
        "{strict:#?}"
    );
    let default = run_from(&marked, "hold{}(s{}(z{}()))", ReadingMode::Default);
    assert_eq!(default.readings(), [IS_VALUE], "{default:#?}");
    assert_eq!(trace(&default), ["late"], "{default:#?}");
    assert_eq!(
        default.pattern.term,
        internal_term(&marked, "vp{}(s{}(z{}()))"),
        "{default:#?}"
    );
}

/// The pattern search of `definition` from `subject` for any configuration (`X:SortS`) in `mode`,
/// over its final states, as [`search_graph`]'s default search is, naming `named`.
fn pattern_search(
    definition: &BackendDefinition,
    subject: &str,
    mode: ReadingMode,
    named: NamedReadings,
) -> (PatternSearchResult, PatternPathSearchResult) {
    let target = from(definition, "X:SortS{}");
    let options = SearchOptions {
        reading_mode: mode,
        named_readings: named,
        ..SearchOptions::default()
    };
    (
        search_pattern(
            definition,
            from(definition, subject),
            &target,
            options.clone(),
        ),
        search_pattern_paths(definition, from(definition, subject), &target, options),
    )
}

/// Whether `incomplete` is one entry, `start` stopped before any step by `go` at
/// `open(anywhere-production-value)`, taking no reading: a strict search's halt there.
fn stops_at_go_before_its_first_step(
    definition: &BackendDefinition,
    incomplete: &[IncompleteSearch],
) -> bool {
    matches!(
        incomplete,
        [IncompleteSearch::Indeterminate {
            state,
            reason: IndeterminateReason::OpenPoint { rule_id, point },
        }] if rule_id == "go"
            && *point == OpenPoint::ANYWHERE_PRODUCTION_VALUE
            && state.pattern == start(definition)
            && state.depth == 0
            && state.trace.is_empty()
            && state.readings().is_empty()
    )
}

/// A pattern search, of states or of paths, takes its definition's load readings as a search
/// does: in default mode its record and each match and incomplete entry list
/// `kk:t491-anywhere-production-value#is-value`, a match that rests on nothing else included
/// (from `begin`, by `other`, to `m(z)`); from `start` the state the step by `go` reaches is
/// reported undecided with the reading. Each step writes a constructor, so each also lists
/// [`ONE_VALUE`], its successor's count (t400). In strict mode it takes no load reading: from
/// `begin` the match by `other` lists only the `one-value` the search names to take that step,
/// and from `start` the search naming nothing stops before its first step, at the step by `go`,
/// whose definedness the load discharged through the reading, naming the parameter.
#[test]
fn a_pattern_search_takes_the_load_readings_as_a_search_does() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    let m_z = internal_term(&marked, "m{}(z{}())");

    let both = [IS_VALUE, ONE_VALUE];
    let (states, paths) = pattern_search(
        &marked,
        "begin{}()",
        ReadingMode::Default,
        NamedReadings::default(),
    );
    assert_eq!(states.readings, both, "{states:#?}");
    assert!(
        matches!(
            states.matches.as_slice(),
            [found] if found.state.pattern.term == m_z && found.state.readings() == both
        ),
        "{states:#?}"
    );
    assert_eq!(paths.readings, both, "{paths:#?}");
    assert!(
        matches!(
            paths.matches.as_slice(),
            [found] if found.witness.pattern.term == m_z
                && k_rust_backend::diagnostic::parameter_readings(&found.witness.diagnostics)
                    == both
        ),
        "{paths:#?}"
    );

    let (states, paths) = pattern_search(
        &marked,
        "start{}()",
        ReadingMode::Default,
        NamedReadings::default(),
    );
    assert_eq!(states.readings, both, "{states:#?}");
    assert!(
        states.matches.is_empty()
            && !states.incomplete.is_empty()
            && states.incomplete.iter().all(|entry| matches!(
                entry,
                IncompleteSearch::Indeterminate { state, .. } if state.readings() == both
            )),
        "{states:#?}"
    );
    assert_eq!(paths.readings, both, "{paths:#?}");

    let (states, paths) = pattern_search(
        &marked,
        "begin{}()",
        ReadingMode::Strict,
        step_count(ReadingMode::Strict),
    );
    assert_eq!(states.readings, [ONE_VALUE], "{states:#?}");
    assert!(
        matches!(
            states.matches.as_slice(),
            [found] if found.state.pattern.term == m_z && found.state.readings() == [ONE_VALUE]
        ),
        "{states:#?}"
    );
    assert_eq!(paths.readings, [ONE_VALUE], "{paths:#?}");
    assert!(
        matches!(
            paths.matches.as_slice(),
            [found] if found.witness.pattern.term == m_z
                && k_rust_backend::diagnostic::parameter_readings(&found.witness.diagnostics)
                    == [ONE_VALUE]
        ),
        "{paths:#?}"
    );

    let (states, paths) = pattern_search(
        &marked,
        "start{}()",
        ReadingMode::Strict,
        NamedReadings::default(),
    );
    assert_eq!(states.readings, [], "{states:#?}");
    assert!(states.matches.is_empty(), "{states:#?}");
    assert!(
        stops_at_go_before_its_first_step(&marked, &states.incomplete),
        "{states:#?}"
    );
    assert_eq!(paths.readings, [], "{paths:#?}");
    assert!(paths.matches.is_empty(), "{paths:#?}");
    assert!(
        stops_at_go_before_its_first_step(&marked, &paths.incomplete),
        "{paths:#?}"
    );
}

/// `kk:t464-total-attribute-alone#states-nothing`, the reading krust takes of `total{}()` alone.
const STATES_NOTHING: ParameterReading = ParameterReading {
    parameter: "total-attribute-meaning",
    reading: "states-nothing",
};

/// The registry row of kk:t493-injective-attribute-alone.
const INJECTIVE_ATTRIBUTE_MEANING: &str = "injective-attribute-meaning";

/// `t` declared with `t_attributes` and `j` with `j_attributes`, neither under any equation or
/// written sentence. The rule `ask-t` rewrites `qt` to `m(z)` where `t(z)` is defined, at
/// priority 40, and `else-t` rewrites `qt` to `m(s(z))` otherwise (`owise`); `ask-j` and
/// `else-j` do the same at `qj` for `j(z)`. Whether `ask-t` (`ask-j`) applies is exactly whether
/// `t(z)` (`j(z)`) is defined.
fn attribute_definition(t_attributes: &str, j_attributes: &str) -> BackendDefinition {
    attribute_definition_with(t_attributes, j_attributes, "")
}

/// [`attribute_definition`] with the written sentences `sentences` beside its rules.
fn attribute_definition_with(
    t_attributes: &str,
    j_attributes: &str,
    sentences: &str,
) -> BackendDefinition {
    let rule = |label: &str, subject: &str, requires: &str, result: &str, attributes: &str| {
        format!(
            r#"  axiom{{}} \rewrites{{SortS{{}}}}(
    \and{{SortS{{}}}}({requires}, {subject}{{}}()),
    \and{{SortS{{}}}}({result}, \top{{SortS{{}}}}())
  ) [label{{}}("{label}"), {attributes}]
"#
        )
    };
    let ceil = |head: &str| format!(r"\ceil{{SortS{{}}, SortS{{}}}}({head}{{}}(z{{}}()))");
    let top = r"\top{SortS{}}()";
    let rules = [
        rule(
            "ask-t",
            "qt",
            &ceil("t"),
            "m{}(z{}())",
            r#"priority{}("40")"#,
        ),
        rule("else-t", "qt", top, "m{}(s{}(z{}()))", "owise{}()"),
        rule(
            "ask-j",
            "qj",
            &ceil("j"),
            "m{}(z{}())",
            r#"priority{}("40")"#,
        ),
        rule("else-j", "qj", top, "m{}(s{}(z{}()))", "owise{}()"),
    ]
    .concat();
    let source = format!(
        r#"[]
module MAIN
  sort SortNat{{}} []
  sort SortS{{}} []
  symbol z{{}}() : SortNat{{}} [constructor{{}}()]
  symbol s{{}}(SortNat{{}}) : SortNat{{}} [constructor{{}}()]
  symbol m{{}}(SortNat{{}}) : SortS{{}} [constructor{{}}()]
  symbol qt{{}}() : SortS{{}} [constructor{{}}()]
  symbol qj{{}}() : SortS{{}} [constructor{{}}()]
  symbol t{{}}(SortNat{{}}) : SortS{{}} [{t_attributes}]
  symbol j{{}}(SortNat{{}}) : SortS{{}} [{j_attributes}]
{rules}{sentences}endmodule []"#
    );
    let syntax = parse_definition(&source).expect("the fixture parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the fixture internalizes")
}

/// `total{}()` alone and `injective{}()` alone.
fn weakest() -> BackendDefinition {
    attribute_definition("total{}()", "injective{}()")
}

/// The contrast: `t` a total function, `j` an injective constructor.
fn stated() -> BackendDefinition {
    attribute_definition("function{}(), total{}()", "constructor{}(), injective{}()")
}

/// The load of a definition with a symbol declared `total{}()` alone records
/// `kk:t464-total-attribute-alone#states-nothing`, the row's weakest reading, weaker than its
/// default. One declared `injective{}()` alone records nothing of kk:t493: the row's default
/// `injectivity-unless-equated` states no value count, so krust's reading no one value from the
/// attribute is the default's, and its one way is asked where a step uses it (ruling a8,
/// 2026-11-29; before it this definition recorded `attribute-only`). A default-mode run over it
/// carries `states-nothing` on its leaves, whichever symbol it meets; a strict run carries none
/// and the load's record is the same. The contrast, where `total{}()` stands beside
/// `function{}()` and `injective{}()` beside `constructor{}()`, records neither and its runs
/// carry no reading.
#[test]
fn an_attribute_read_alone_is_recorded_on_the_load_and_its_contrast_is_not() {
    let weakest = weakest();
    assert_eq!(weakest.load_readings(), [STATES_NOTHING]);
    assert_eq!(
        weakest.load_readings().iter().map(id).collect::<Vec<_>>(),
        ["kk:t464-total-attribute-alone#states-nothing"]
    );
    let only_total = attribute_definition("total{}()", "constructor{}(), injective{}()");
    assert_eq!(only_total.load_readings(), [STATES_NOTHING]);
    let only_injective = attribute_definition("function{}(), total{}()", "injective{}()");
    assert_eq!(only_injective.load_readings(), []);
    let stated = stated();
    assert_eq!(stated.load_readings(), []);

    let default = leaves_from(&weakest, "qt{}()", ReadingMode::Default);
    assert!(
        !default.is_empty()
            && default
                .iter()
                .all(|leaf| leaf.readings() == [STATES_NOTHING]),
        "{default:#?}"
    );
    let strict = leaves_from(&weakest, "qt{}()", ReadingMode::Strict);
    assert!(
        !strict.is_empty() && strict.iter().all(|leaf| leaf.readings().is_empty()),
        "{strict:#?}"
    );
    // The contrast steps by `ask-t` to `m(z)`, whose count rests on `one-value` alone (t400).
    let contrast = run_from(&stated, "qt{}()", ReadingMode::Default);
    assert_eq!(contrast.readings(), [ONE_VALUE], "{contrast:#?}");
}

/// `kk:t493-injective-attribute-alone`'s default `injectivity-unless-equated` (ruling a8,
/// 2026-11-29) states no value count at a symbol written without `function{}()` or with
/// `anywhere{}()`, so the load records nothing of the row at any such symbol, whatever else it
/// carries; its one way is asked where a step uses it (`src/tests/injective_attribute.rs`).
/// Before the ruling the first three rows recorded `attribute-only`, the default
/// `unique-output` stating one value there. `t` is a total function in every row.
#[test]
fn an_injective_symbol_in_the_row_scope_records_nothing_at_load() {
    let t = "function{}(), total{}()";
    let plain = attribute_definition(t, "injective{}()");
    assert_eq!(plain.load_readings(), []);
    let anywhere_plain = attribute_definition(t, "anywhere{}(), injective{}()");
    assert_eq!(anywhere_plain.load_readings(), []);
    let anywhere_partial = attribute_definition(t, "function{}(), anywhere{}(), injective{}()");
    assert_eq!(anywhere_partial.load_readings(), []);
    let anywhere_total =
        attribute_definition(t, "function{}(), total{}(), anywhere{}(), injective{}()");
    assert_eq!(anywhere_total.load_readings(), []);
    let total = attribute_definition(t, "function{}(), total{}(), injective{}()");
    assert_eq!(total.load_readings(), []);
    // `functional{}()` gives the one value, so `injective{}()` records nothing; that one value
    // rests on `functional{}()` alone, no sentence stating it, so a step that uses it records
    // the row's default there, and the load records nothing of it (the tests below).
    let functional = attribute_definition(t, "functional{}(), injective{}()");
    assert_eq!(functional.load_readings(), []);
}

/// `kk:t397-functional-attribute-alone#functional-axiom`, the default krust takes of
/// `functional{}()` where no written sentence states the one value.
const FUNCTIONAL_AXIOM: ParameterReading = ParameterReading {
    parameter: "functional-attribute-meaning",
    reading: "functional-axiom",
};

/// The written one-value sentence (form F1) of `j`: exactly one value at every argument.
const J_ONE_VALUE: &str = r"  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, j{}(K0:SortNat{}))) []
";

/// The load records no reading of kk:t397-functional-attribute-alone (a8 ruling 2026-11-28: a
/// reading is recorded where an answer rests on it, nowhere else), whether a symbol's one value
/// rests on `functional{}()` alone (alone, beside `function{}()` as the prelude's `append`, or
/// beside `total{}()` without `function{}()`, which states no one value) or something else gives
/// it (a written one-value sentence, `constructor{}()`, `function{}()` beside `total{}()`). `t`
/// is a total function in every row.
#[test]
fn the_load_records_no_reading_of_the_functional_attribute() {
    let t = "function{}(), total{}()";
    for j in [
        "functional{}()",
        "function{}(), functional{}()",
        "total{}(), functional{}()",
        "constructor{}(), functional{}()",
        "function{}(), total{}(), functional{}()",
    ] {
        assert_eq!(attribute_definition(t, j).load_readings(), [], "{j}");
        let written = attribute_definition_with(t, j, J_ONE_VALUE);
        assert_eq!(written.load_readings(), [], "{j} with its sentence");
    }
}

/// Where `j`'s one value rests on `functional{}()` alone, the step that uses it records it: a
/// default-mode run from `qj`, whose `ask-j` asks whether `j(z)` is defined, takes
/// `functional-axiom`, applies `ask-j` and records the reading on its leaf; a run from `qt`,
/// which never meets `j`, records nothing. A strict run from `qj` stops at `ask-j`, taking no
/// reading (the `open(functional-attribute-meaning)` halt): under `stated-laws-only` `j(z)` may
/// denote nothing, so whether `ask-j` or `else-j` applies differs between the readings. A
/// strict run from `qt` is untouched. The contrasts, `j` with its one-value sentence written or
/// declared `function{}()` beside `total{}()`, apply `ask-j` in both modes with no reading of
/// `functional-attribute-meaning`. Every step here writes `m`, a constructor, so its
/// successor's count (t400) rests on [`ONE_VALUE`]: default runs record it, and the strict runs
/// that pin a step name it (listing it).
#[test]
fn a_step_using_a_functional_alone_one_value_records_it_and_a_strict_run_stops_there() {
    let t = "function{}(), total{}()";
    for j in [
        "functional{}()",
        "function{}(), functional{}()",
        "total{}(), functional{}()",
    ] {
        let alone = attribute_definition(t, j);
        let default = run_from(&alone, "qj{}()", ReadingMode::Default);
        assert_eq!(trace(&default), ["ask-j"], "{j}: {default:#?}");
        assert_eq!(
            default.readings(),
            [ONE_VALUE, FUNCTIONAL_AXIOM],
            "{j}: {default:#?}"
        );
        assert_eq!(
            default.readings().iter().map(id).collect::<Vec<_>>(),
            [
                "kk:t400-ctor-functional#one-value",
                "kk:t397-functional-attribute-alone#functional-axiom"
            ],
            "{j}"
        );
        let elsewhere = run_from(&alone, "qt{}()", ReadingMode::Default);
        assert_eq!(trace(&elsewhere), ["ask-t"], "{j}: {elsewhere:#?}");
        assert_eq!(elsewhere.readings(), [ONE_VALUE], "{j}: {elsewhere:#?}");
        let strict = run_from(&alone, "qj{}()", ReadingMode::Strict);
        assert_eq!(strict.readings(), [], "{j}: {strict:#?}");
        assert_eq!(trace(&strict), Vec::<&str>::new(), "{j}: {strict:#?}");
        assert!(
            matches!(
                &strict.halt_reason,
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, point })
                    if rule_id == "ask-j" && *point == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
            ),
            "{j}: {strict:#?}"
        );
        let strict_elsewhere = stepped_from(&alone, "qt{}()", ReadingMode::Strict);
        assert_eq!(
            trace(&strict_elsewhere),
            ["ask-t"],
            "{j}: {strict_elsewhere:#?}"
        );
        assert_eq!(
            strict_elsewhere.readings(),
            [ONE_VALUE],
            "{j}: {strict_elsewhere:#?}"
        );
    }
    for contrast in [
        attribute_definition_with(t, "functional{}()", J_ONE_VALUE),
        attribute_definition(t, "function{}(), total{}(), functional{}()"),
    ] {
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let leaf = stepped_from(&contrast, "qj{}()", mode);
            assert_eq!(trace(&leaf), ["ask-j"], "{leaf:#?}");
            assert_eq!(leaf.readings(), [ONE_VALUE], "{leaf:#?}");
        }
    }
}

/// At a symbol written with `function{}()` and without `anywhere{}()` the row
/// `injective-attribute-meaning` does not reach `injective{}()` (ruling a8, 2026-11-28): its
/// default `unique-output` would add totality to a function the text declares partial. krust
/// reads nothing from the attribute there, so the load of a definition whose one injective
/// symbol is such a partial function records nothing of the row, and its default-mode runs
/// carry no reading of it. Before the ruling this definition recorded `attribute-only`.
#[test]
fn an_injective_partial_function_without_anywhere_records_nothing_of_the_row() {
    let partial = attribute_definition("function{}(), total{}()", "function{}(), injective{}()");
    assert_eq!(partial.load_readings(), []);
    let leaves = leaves_from(&partial, "qj{}()", ReadingMode::Default);
    assert!(
        !leaves.is_empty()
            && leaves.iter().all(|leaf| leaf
                .readings()
                .iter()
                .all(|reading| reading.parameter != INJECTIVE_ATTRIBUTE_MEANING)),
        "{leaves:#?}"
    );
}

/// The definedness question `\ceil(head(z))` in a strict request over `definition`.
fn strict_ceil(definition: &BackendDefinition, head: &str) -> RequestAnswer<Predicate> {
    let source = format!(r"\ceil{{SortS{{}}, SortS{{}}}}({head}{{}}(z{{}}()))");
    let syntax = parse_pattern(&source).expect("the question parses");
    let (predicate, _) = definition
        .admit_unverified(&syntax, &[])
        .internalize_predicate()
        .expect("the question internalizes");
    read_request(ReadingMode::Strict, definition, &[], || {
        crate::support::unstopped::simplify_predicate_with_solver(
            definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the question simplifies")
    })
}

/// The strict definedness question and the strict run at `head` over [`weakest`], where `head`'s
/// attribute is read alone: `\ceil(head(z))` stays the residual obligation itself, neither
/// `\top` nor `\bottom`, and the request takes no reading. The run from `subject` halts on it,
/// undecided, before any step: its one leaf is `subject`, halted on `ask`'s `requires`
/// `\ceil(head(z))`, so neither `ask` nor the `owise` rule beside it fired. Over [`stated`] the
/// question answers `\top` and the strict run steps by `ask` alone to `m(z)`, the `owise` rule
/// blocked.
fn strict_question_is_undecided(head: &str, subject: &str, ask: &str) {
    let weakest = weakest();
    let application = internal_term(&weakest, &format!("{head}{{}}(z{{}}())"));
    assert_eq!(
        strict_ceil(&weakest, head),
        RequestAnswer::Answered {
            value: Predicate::Ceil(application.clone()),
            readings: vec![],
        }
    );
    let leaf = run_from(&weakest, subject, ReadingMode::Strict);
    assert_eq!(trace(&leaf), Vec::<&str>::new(), "{leaf:#?}");
    assert_eq!(
        leaf.pattern.term,
        internal_term(&weakest, subject),
        "{leaf:#?}"
    );
    assert!(
        matches!(
            &leaf.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::Requires { rule_id, predicates })
                if rule_id == ask && *predicates == [Predicate::Ceil(application.clone())]
        ),
        "{leaf:#?}"
    );

    let stated = stated();
    assert_eq!(
        strict_ceil(&stated, head),
        RequestAnswer::Answered {
            value: Predicate::True,
            readings: vec![],
        }
    );
    // The step by `ask` writes `m(z)`, whose count rests on `one-value` (t400): the run names it.
    let leaves = leaves_naming(
        &stated,
        subject,
        ReadingMode::Strict,
        step_count(ReadingMode::Strict),
    );
    assert!(
        matches!(
            leaves.as_slice(),
            [leaf] if trace(leaf) == [ask]
                && leaf.pattern.term == internal_term(&stated, "m{}(z{}())")
                && leaf.pattern.constraints.is_empty()
        ),
        "{leaves:#?}"
    );
}

/// In strict mode the definedness of `t(z)`, `t` declared `total{}()` alone, is not decided: the
/// reading krust takes, `states-nothing`, states nothing, and no step halts at the row (orchestrator
/// ruling 2026-11-27), so the question leaves a residual `\ceil` and the run from `qt` halts
/// undecided on `ask-t`'s `requires`, with the `owise` rule `else-t` not fired. The contrast, `t`
/// a total function, answers `\top` and steps by `ask-t`.
#[test]
fn a_strict_definedness_question_at_a_total_alone_head_is_not_decided() {
    strict_question_is_undecided("t", "qt{}()", "ask-t");
}

/// In strict mode the definedness of `j(z)`, `j` declared `injective{}()` alone, is not decided:
/// krust reads the attribute as stating nothing (`attribute-only`), and no step halts at the row
/// (orchestrator ruling 2026-11-27), so the question leaves a residual `\ceil` and the run from
/// `qj` halts undecided on `ask-j`'s `requires`, with the `owise` rule `else-j` not fired. The
/// contrast, `j` an injective constructor, answers `\top` and steps by `ask-j`.
#[test]
fn a_strict_definedness_question_at_an_injective_alone_head_is_not_decided() {
    strict_question_is_undecided("j", "qj{}()", "ask-j");
}

/// `vp`, declared with `attributes`, has the anywhere equation `vp(z) = m(z)` of [`definition`].
/// The rule `deny` rewrites `probe` to `m(z)` where `vp(s(z))` is not defined, at priority 40,
/// and `allow` rewrites `probe` to `m(s(z))` otherwise (`owise`). Under `is-value` the
/// irreducible `vp(s(z))` is defined, so `deny`'s `requires` is false and `allow` steps; under
/// `may-denote-nothing` it may hold, so `deny`'s refutation, which lets `allow` fire, rests on
/// the reading.
fn withheld_definition(attributes: &str) -> BackendDefinition {
    let source = format!(
        r#"[]
module MAIN
  sort SortNat{{}} []
  sort SortS{{}} []
  symbol z{{}}() : SortNat{{}} [constructor{{}}()]
  symbol s{{}}(SortNat{{}}) : SortNat{{}} [constructor{{}}()]
  symbol m{{}}(SortNat{{}}) : SortS{{}} [constructor{{}}()]
  symbol probe{{}}() : SortS{{}} [constructor{{}}()]
  symbol vp{{}}(SortNat{{}}) : SortS{{}} [{attributes}]
  axiom{{R}} \implies{{R}}(
    \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortNat{{}}, R}}(X0:SortNat{{}}, z{{}}()), \top{{R}}())),
    \equals{{SortS{{}}, R}}(vp{{}}(X0:SortNat{{}}), \and{{SortS{{}}}}(m{{}}(z{{}}()), \top{{SortS{{}}}}()))
  ) [anywhere{{}}()]
  axiom{{}} \rewrites{{SortS{{}}}}(
    \and{{SortS{{}}}}(\not{{SortS{{}}}}(\ceil{{SortS{{}}, SortS{{}}}}(vp{{}}(s{{}}(z{{}}())))), probe{{}}()),
    \and{{SortS{{}}}}(m{{}}(z{{}}()), \top{{SortS{{}}}}())
  ) [label{{}}("deny"), priority{{}}("40")]
  axiom{{}} \rewrites{{SortS{{}}}}(
    \and{{SortS{{}}}}(\top{{SortS{{}}}}(), probe{{}}()),
    \and{{SortS{{}}}}(m{{}}(s{{}}(z{{}}())), \top{{SortS{{}}}}())
  ) [label{{}}("allow"), owise{{}}()]
endmodule []"#
    );
    let syntax = parse_definition(&source).expect("the fixture parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the fixture internalizes")
}

/// A strict run whose refutation of `deny` would rest on `is-value` halts on `probe` naming
/// `deny` and `anywhere-production-value`, and the `owise` rule `allow` does not fire: the run's
/// own simplification of `deny`'s `requires` stops at the parameter (the stop reaches the attempt
/// through `open_point::stopped_since`, before any withholding scope is asked). The default-mode
/// contrast steps by `allow` to `m(s(z))` and records the reading. The withholding scopes' own
/// answer inside a strict run is covered by `open_point`'s unit test
/// `a_withholding_scope_answers_a_load_reading_as_the_run_around_it`.
///
/// With `vp` also declared `total{}()` (and so `total{}()` without `function{}()`), the load
/// records `kk:t464-total-attribute-alone#states-nothing` beside `is-value`, and the strict halt
/// names `anywhere-production-value` only: no step halts at `total-attribute-meaning`
/// (orchestrator ruling 2026-11-27), whose reading discharges nothing.
#[test]
fn a_strict_refutation_resting_on_the_reading_halts_and_owise_does_not_fire() {
    for (attributes, recorded) in [
        (PLAIN_VALUE_PRODUCTION, vec![IS_VALUE]),
        (
            "total{}(), anywhere{}(), value-production{}()",
            vec![IS_VALUE, STATES_NOTHING],
        ),
    ] {
        let definition = withheld_definition(attributes);
        assert_eq!(definition.load_readings(), recorded, "{attributes}");

        let strict = run_from(&definition, "probe{}()", ReadingMode::Strict);
        assert_eq!(strict.readings(), [], "{strict:#?}");
        assert_eq!(trace(&strict), Vec::<&str>::new(), "{strict:#?}");
        assert!(
            matches!(
                &strict.halt_reason,
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, point })
                    if rule_id == "deny" && *point == OpenPoint::ANYWHERE_PRODUCTION_VALUE
            ),
            "{attributes}: {strict:#?}"
        );

        // The step by `allow` writes `m(s(z))`, whose count rests on `one-value` (t400).
        let default = run_from(&definition, "probe{}()", ReadingMode::Default);
        let mut expected = recorded.clone();
        expected.push(ONE_VALUE);
        expected.sort();
        assert_eq!(default.readings(), expected, "{default:#?}");
        assert_eq!(trace(&default), ["allow"], "{default:#?}");
        assert_eq!(
            default.pattern.term,
            internal_term(&definition, "m{}(s{}(z{}()))"),
            "{default:#?}"
        );
    }
}

/// `definition.ground_defined(subject)` in a request of `mode`: a judgement made in a withholding
/// scope (`open_point::reading_free`) inside the request's scope.
fn ground_defined_in(
    definition: &BackendDefinition,
    subject: &str,
    mode: ReadingMode,
) -> RequestAnswer<bool> {
    let term = internal_term(definition, subject);
    read_request(mode, definition, &[], || definition.ground_defined(&term))
}

/// The withholding scope of `ground_defined` answers as the request around it does. In a strict
/// request, whether the irreducible `vp(s(z))` is defined rests on `is-value`, so the judgement
/// does not take it and the request answers `open(anywhere-production-value)`; in a default
/// request it answers `true` and records the reading. This is a strict request's scope, not an
/// execution's; the state-match route of a strict search (`rewrite::state_match`) is not covered
/// here. At `t(z)` and `j(z)` over [`weakest`], whose attributes are read alone, the strict
/// judgement is `false`, naming nothing: no step halts at those rows (orchestrator ruling
/// 2026-11-27); over [`stated`] it is `true`.
#[test]
fn a_withholding_judgement_inside_a_strict_request_answers_as_the_request() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    assert_eq!(
        ground_defined_in(&marked, "vp{}(s{}(z{}()))", ReadingMode::Strict),
        RequestAnswer::Open(OpenPoint::ANYWHERE_PRODUCTION_VALUE)
    );
    assert_eq!(
        ground_defined_in(&marked, "vp{}(s{}(z{}()))", ReadingMode::Default),
        RequestAnswer::Answered {
            value: true,
            readings: vec![IS_VALUE],
        }
    );
    // The contrast: the same request at a term that rests on no reading.
    assert_eq!(
        ground_defined_in(&marked, "m{}(z{}())", ReadingMode::Strict),
        RequestAnswer::Answered {
            value: true,
            readings: vec![],
        }
    );

    let weakest = weakest();
    let stated = stated();
    for subject in ["t{}(z{}())", "j{}(z{}())"] {
        assert_eq!(
            ground_defined_in(&weakest, subject, ReadingMode::Strict),
            RequestAnswer::Answered {
                value: false,
                readings: vec![],
            },
            "{subject}"
        );
        assert_eq!(
            ground_defined_in(&stated, subject, ReadingMode::Strict),
            RequestAnswer::Answered {
                value: true,
                readings: vec![],
            },
            "{subject}"
        );
    }
}

/// `kk:t400-ctor-functional#one-value`, the default krust takes of a constructor term where no
/// written sentence states its one value.
const ONE_VALUE: ParameterReading = ParameterReading {
    parameter: "constructor-term-value-count",
    reading: "one-value",
};

/// A definition whose constructor `m` carries `m_attributes` beside `constructor{}()`, with
/// `sentences` added: `same` rewrites `pair(X, X)`, binding `X` twice on its left side, and
/// `twice` rewrites `dup(X)` to `pair(X, X)`, using `X` twice on its right side. `z` and the
/// other constructors have their one-value sentences (form F1) written, as kompile writes them,
/// so only `m`'s one value is open.
fn value_count_definition(m_attributes: &str, sentences: &str) -> BackendDefinition {
    let f1 = |symbol: &str, sort: &str, arguments: &str| {
        format!(
            "  axiom{{R}} \\exists{{R}}(Val:{sort}{{}}, \\equals{{{sort}{{}}, R}}(Val:{sort}{{}}, {symbol}{{}}({arguments}))) []\n"
        )
    };
    let stated = [
        f1("z", "SortNat", ""),
        f1("yes", "SortS", ""),
        f1("pair", "SortS", "K0:SortS{}, K1:SortS{}"),
        f1("dup", "SortS", "K0:SortS{}"),
    ]
    .concat();
    let source = format!(
        r#"[]
module MAIN
  sort SortNat{{}} []
  sort SortS{{}} []
  symbol z{{}}() : SortNat{{}} [constructor{{}}()]
  symbol m{{}}(SortNat{{}}) : SortS{{}} [constructor{{}}(){m_attributes}]
  symbol pair{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}()]
  symbol dup{{}}(SortS{{}}) : SortS{{}} [constructor{{}}()]
  symbol yes{{}}() : SortS{{}} [constructor{{}}()]
  axiom{{}} \rewrites{{SortS{{}}}}(
    \and{{SortS{{}}}}(\top{{SortS{{}}}}(), pair{{}}(X:SortS{{}}, X:SortS{{}})),
    \and{{SortS{{}}}}(yes{{}}(), \top{{SortS{{}}}}())
  ) [label{{}}("same")]
  axiom{{}} \rewrites{{SortS{{}}}}(
    \and{{SortS{{}}}}(\top{{SortS{{}}}}(), dup{{}}(X:SortS{{}})),
    \and{{SortS{{}}}}(pair{{}}(X:SortS{{}}, X:SortS{{}}), \top{{SortS{{}}}}())
  ) [label{{}}("twice")]
{stated}{sentences}endmodule []"#
    );
    let syntax = parse_definition(&source).expect("the fixture parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the fixture internalizes")
}

/// `m`'s one-value sentence (form F1).
const M_ONE_VALUE: &str = r"  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, m{}(K0:SortNat{}))) []
";

/// A step that reads two occurrences of a constructor term as one element rests on
/// kk:t400-ctor-functional's `one-value` where no written sentence states the constructor's one
/// value: under `at-least-one` `m(z)` may denote several elements, so `pair(m(z), m(z))` need not
/// be an instance of `pair(X, X)`, and `dup(m(z))`'s successor would not be `pair(m(z), m(z))`'s
/// every state. A default-mode run takes the reading where it uses it and records it on the
/// leaf; a strict run stops there, taking no reading (the `open(constructor-term-value-count)`
/// halt). The load records nothing (ruling a8: a reading is recorded where an answer rests on
/// it, nowhere else), and `m` with its sentence written reads nothing at the repetition; its
/// steps, writing constructors, rest on `one-value` for their successor's count (t400), which a
/// default run records and a strict run names.
#[test]
fn a_step_reading_a_constructor_term_as_one_element_records_one_value() {
    let open = value_count_definition("", "");
    assert_eq!(open.load_readings(), []);
    for (subject, steps) in [
        ("pair{}(m{}(z{}()), m{}(z{}()))", vec!["same"]),
        ("dup{}(m{}(z{}()))", vec!["twice", "same"]),
    ] {
        let default = run_from(&open, subject, ReadingMode::Default);
        assert_eq!(trace(&default), steps, "{subject}: {default:#?}");
        assert_eq!(default.readings(), [ONE_VALUE], "{subject}: {default:#?}");
        assert_eq!(
            default.readings().iter().map(id).collect::<Vec<_>>(),
            ["kk:t400-ctor-functional#one-value"],
            "{subject}"
        );
        let strict = run_from(&open, subject, ReadingMode::Strict);
        assert_eq!(strict.readings(), [], "{subject}: {strict:#?}");
        assert_eq!(trace(&strict), Vec::<&str>::new(), "{subject}: {strict:#?}");
    }
    // The right side's repetition stops the strict run at `twice`, naming the point.
    let strict = run_from(&open, "dup{}(m{}(z{}()))", ReadingMode::Strict);
    assert!(
        matches!(
            &strict.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, point })
                if rule_id == "twice" && *point == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
        ),
        "{strict:#?}"
    );
    // A repeated term holding no constructor whose one value is open rests on nothing; each
    // step still writes a constructor (`pair`, `yes`), whose successor's count (t400) rests on
    // `one-value`, a written one-value sentence stating its at-least part alone under
    // `at-least-one`: the strict run names it to take both steps, and lists it.
    let elsewhere = stepped_from(&open, "dup{}(yes{}())", ReadingMode::Strict);
    assert_eq!(trace(&elsewhere), ["twice", "same"], "{elsewhere:#?}");
    assert_eq!(elsewhere.readings(), [ONE_VALUE], "{elsewhere:#?}");
    let stated = value_count_definition("", M_ONE_VALUE);
    for subject in ["pair{}(m{}(z{}()), m{}(z{}()))", "dup{}(m{}(z{}()))"] {
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let leaf = stepped_from(&stated, subject, mode);
            assert!(!trace(&leaf).is_empty(), "{subject} {mode:?}: {leaf:#?}");
            assert_eq!(
                leaf.readings(),
                [ONE_VALUE],
                "{subject} {mode:?}: {leaf:#?}"
            );
        }
    }
}

/// At a constructor also declared `functional{}()` with no one-value sentence written (in a
/// kompiled text, the prelude's `kseq` and `dotk`), no sentence speaks of it, so its at most one
/// value is kk:t397's `functional-axiom` alone (ruling a8 (1), `value_count_reading`;
/// superseding a8's earlier "both readings"). The run's other constructors (`pair`, `yes`) have
/// their one-value sentences written, so the steps writing them rest on t400's `one-value`: a
/// default-mode run records each reading at its own symbols, and a strict run stops at `twice`,
/// where `m(z())`'s repeated use asks kk:t397's point.
#[test]
fn a_functional_constructor_rests_on_the_functional_axiom_alone_where_its_one_value_is_used() {
    let functional = value_count_definition(", functional{}()", "");
    assert_eq!(functional.load_readings(), []);
    let default = run_from(&functional, "dup{}(m{}(z{}()))", ReadingMode::Default);
    assert_eq!(trace(&default), ["twice", "same"], "{default:#?}");
    let mut readings = default.readings().to_vec();
    readings.sort_by_key(id);
    assert_eq!(readings, [FUNCTIONAL_AXIOM, ONE_VALUE], "{default:#?}");
    let strict = run_from(&functional, "dup{}(m{}(z{}()))", ReadingMode::Strict);
    assert!(
        matches!(
            &strict.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, point })
                if rule_id == "twice" && *point == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
        ),
        "{strict:#?}"
    );
}
