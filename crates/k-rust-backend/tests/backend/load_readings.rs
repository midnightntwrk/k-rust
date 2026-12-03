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
    definition::{BackendDefinition, DefinitionError},
    open_point::{
        OpenPoint, OpenPoints, Parameter, ParameterReading, ReadingMode, RequestAnswer,
        read_request,
    },
    proof::{
        ProofIndeterminateReason, ProofLeafOutcome, ProofOptions, ProofResult, ProofStatus,
        prove_claim,
    },
    rewrite::{ExecutionLeaf, ExecutionOptions, HaltReason, IndeterminateReason, Pattern},
    rule::{AxiomError, NextNotEntailed, Predicate},
    search::{
        IncompleteSearch, PatternPathSearchResult, PatternSearchResult, SearchOptions,
        search_graph, search_pattern, search_pattern_paths,
    },
    simplify::{SimplificationError, SimplificationOptions},
    smt::NoSolver,
};
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::support::{internal_term, with_constructor_axioms};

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
    definition_with(attributes, "")
}

/// [`definition`] with the sentences `sentences` added to its module.
fn definition_with(attributes: &str, sentences: &str) -> BackendDefinition {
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
{sentences}
endmodule []"#
    );
    // A frontend's emission states its constructors' no-confusion and injectivity sentences
    // (`support::with_constructor_axioms`): the runs separate and decompose `z`, `s`, `m`,
    // `start`, `begin` and `hold` by a written sentence, not by kk:t396-ctor-attribute-alone.
    let syntax = with_constructor_axioms(parse_definition(&source).expect("the fixture parses"));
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
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        from(definition, subject),
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &NoSolver,
    )
    .leaves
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
/// [`APPLIED_BLOCKS`], where the step rests on it.
#[test]
fn every_run_over_the_definition_takes_its_load_readings() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    let plain = definition(ANYWHERE_ONLY);

    let leaf = run(&marked, ReadingMode::Default);
    assert_eq!(leaf.readings(), [IS_VALUE], "{leaf:#?}");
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
                .all(|leaf| leaf.readings() == [APPLIED_BLOCKS]),
        "{unmarked:#?}"
    );

    // The search reaches `vp(s(z))` and cannot refute `go`'s match there without a solver (a
    // plain head is not free, `kk:t490`), so it reports the state as indeterminate; that state
    // carries the reading, as does the search's record.
    let searched = search_graph(&marked, start(&marked), SearchOptions::default());
    assert_eq!(searched.readings, [IS_VALUE], "{searched:#?}");
    let reported = searched
        .states
        .iter()
        .chain(searched.incomplete.iter().filter_map(|entry| match entry {
            IncompleteSearch::Indeterminate { state, .. } => Some(state),
            _ => None,
        }))
        .collect::<Vec<_>>();
    assert!(
        !reported.is_empty() && reported.iter().all(|state| state.readings() == [IS_VALUE]),
        "{searched:#?}"
    );
    let searched = search_graph(&plain, start(&plain), SearchOptions::default());
    assert_eq!(searched.readings, [APPLIED_BLOCKS], "{searched:#?}");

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
/// from `begin` steps by `other`, whose discharge rested on nothing, and halts at the leaf `m(z)`
/// by rule `other`, at the count its end claims, not at `anywhere-production-value`. A default run
/// from `start` steps by `go` and records the reading.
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
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                if rule_id == "go" && *points == OpenPoint::ANYWHERE_PRODUCTION_VALUE
        ),
        "{strict:#?}"
    );

    // The contrast: the same definition, a strict run that meets no step resting on the reading.
    let avoiding = run_from(&marked, "begin{}()", ReadingMode::Strict);
    assert_eq!(avoiding.readings(), [], "{avoiding:#?}");
    assert_eq!(trace(&avoiding), ["other"], "{avoiding:#?}");
    assert_eq!(
        avoiding.pattern.term,
        internal_term(&marked, "m{}(z{}())"),
        "{avoiding:#?}"
    );
    // It halts at the leaf `m(z)`, past the step by `other`, at the count of `m(z)`'s constructor
    // its end claims (kk:t400-ctor-functional, asked at an end, ruling a8): no step on its path
    // rested on `anywhere-production-value`. Re-recorded (ruling a8): the end asks the count.
    assert!(
        matches!(
            &avoiding.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                if rule_id == "other" && *points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
        ),
        "{avoiding:#?}"
    );

    let default = run(&marked, ReadingMode::Default);
    assert_eq!(default.readings(), [IS_VALUE], "{default:#?}");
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
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                if rule_id == "late" && *points == OpenPoint::ANYWHERE_PRODUCTION_VALUE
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
/// over its final states, as [`search_graph`]'s default search is, naming the readings `named`
/// (`SearchOptions::named_readings`).
fn pattern_search(
    definition: &BackendDefinition,
    subject: &str,
    mode: ReadingMode,
    named: &[&str],
) -> (PatternSearchResult, PatternPathSearchResult) {
    let target = from(definition, "X:SortS{}");
    let options = SearchOptions {
        reading_mode: mode,
        named_readings: k_rust_backend::open_point::NamedReadings::from_ids(named)
            .expect("the named readings are ones krust takes"),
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
            reason: IndeterminateReason::OpenPoint { rule_id, points, .. },
        }] if rule_id == "go"
            && *points == OpenPoint::ANYWHERE_PRODUCTION_VALUE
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
/// reported undecided with the reading. In strict mode it takes none: from `begin` the match by
/// `other` lists only the `one-value` the search names (its count as a result), and from `start`
/// the search stops before its first step, at the step by
/// `go`, whose definedness the load discharged through the reading, naming the parameter.
#[test]
fn a_pattern_search_takes_the_load_readings_as_a_search_does() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    let m_z = internal_term(&marked, "m{}(z{}())");

    // The match `m(z)` is a result: it claims each element of its term reached, which rests on
    // the count of `m(z)`'s constructor (kk:t400-ctor-functional, asked at a search's result,
    // ruling a8), so a default search also records `one-value` there. Re-recorded (ruling a8).
    let (states, paths) = pattern_search(&marked, "begin{}()", ReadingMode::Default, &[]);
    assert_eq!(states.readings, [IS_VALUE, ONE_VALUE], "{states:#?}");
    assert!(
        matches!(
            states.matches.as_slice(),
            [found] if found.state.pattern.term == m_z
                && found.state.readings() == [IS_VALUE, ONE_VALUE]
        ),
        "{states:#?}"
    );
    assert_eq!(paths.readings, [IS_VALUE, ONE_VALUE], "{paths:#?}");
    assert!(
        matches!(
            paths.matches.as_slice(),
            [found] if found.witness.pattern.term == m_z
                && k_rust_backend::diagnostic::parameter_readings(&found.witness.diagnostics)
                    == [IS_VALUE, ONE_VALUE]
        ),
        "{paths:#?}"
    );

    let (states, paths) = pattern_search(&marked, "start{}()", ReadingMode::Default, &[]);
    assert_eq!(states.readings, [IS_VALUE], "{states:#?}");
    assert!(
        states.matches.is_empty()
            && !states.incomplete.is_empty()
            && states.incomplete.iter().all(|entry| matches!(
                entry,
                IncompleteSearch::Indeterminate { state, .. } if state.readings() == [IS_VALUE]
            )),
        "{states:#?}"
    );
    assert_eq!(paths.readings, [IS_VALUE], "{paths:#?}");

    // The strict search names `one-value`, which the match's count rests on, so the match stands
    // and lists that reading alone: no load reading is taken.
    let one_value = ["kk:t400-ctor-functional#one-value"];
    let (states, paths) = pattern_search(&marked, "begin{}()", ReadingMode::Strict, &one_value);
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

    let (states, paths) = pattern_search(&marked, "start{}()", ReadingMode::Strict, &[]);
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
    // The contrast takes no attribute reading; its end `m(z)` asks the count of its constructor
    // (kk:t400-ctor-functional, asked at an end, ruling a8), which is no load reading.
    // Re-recorded (ruling a8).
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
/// declared `function{}()` beside `total{}()`, apply `ask-j` in both modes with no reading.
#[test]
fn a_step_using_a_functional_alone_one_value_records_it_and_a_strict_run_stops_there() {
    let t = "function{}(), total{}()";
    for j in [
        "functional{}()",
        "function{}(), functional{}()",
        "total{}(), functional{}()",
    ] {
        let alone = attribute_definition(t, j);
        // Every default leaf here, an end at `m(..)`, also records the count of its constructor
        // (kk:t400-ctor-functional, asked at an end, ruling a8): `one-value`, whatever `j` is.
        // Re-recorded (ruling a8).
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
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                    if rule_id == "ask-j" && *points == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
            ),
            "{j}: {strict:#?}"
        );
        let strict_elsewhere = run_from(&alone, "qt{}()", ReadingMode::Strict);
        assert_eq!(
            trace(&strict_elsewhere),
            ["ask-t"],
            "{j}: {strict_elsewhere:#?}"
        );
    }
    for contrast in [
        attribute_definition_with(t, "functional{}()", J_ONE_VALUE),
        attribute_definition(t, "function{}(), total{}(), functional{}()"),
    ] {
        // No reading of the functional attribute in either mode; default records the end's
        // `one-value` (above), and a strict run takes none.
        for (mode, readings) in [
            (ReadingMode::Default, &[ONE_VALUE][..]),
            (ReadingMode::Strict, &[]),
        ] {
            let leaf = run_from(&contrast, "qj{}()", mode);
            assert_eq!(trace(&leaf), ["ask-j"], "{leaf:#?}");
            assert_eq!(leaf.readings(), readings, "{leaf:#?}");
        }
    }
}

/// The second anywhere equation of `vp`, `vp(z) = m(s(z))`: beside `vp(z) = m(z)` the
/// critical-pair check does not show the pair joins, so it withdraws `vp`'s claims.
const VP_SECOND_EQUATION: &str = r"  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, z{}()), \top{R}())),
    \equals{SortS{}, R}(vp{}(X0:SortNat{}), \and{SortS{}}(m{}(s{}(z{}())), \top{SortS{}}()))
  ) [anywhere{}()]
";

/// The written one-value sentence (form F1) of `vp`.
const VP_ONE_VALUE: &str = r"  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, vp{}(K0:SortNat{}))) []
";

/// The rule ids whose discharge rested on kk:t397's `functional-axiom`.
fn functional_rested_rules(definition: &BackendDefinition) -> Vec<String> {
    let mut rested = definition
        .rewrite_theory()
        .values()
        .flat_map(|groups| groups.values().flatten())
        .filter(|rule| {
            rule.rule
                .computed_attributes
                .discharge_rests_on_functional_axiom
        })
        .map(|rule| rule.rule.attributes.unique_id.clone())
        .collect::<Vec<_>>();
    rested.sort();
    rested.dedup();
    rested
}

/// `vp` written `anywhere{}()` and `functional{}()`, with no sentence stating its one value, and
/// withdrawn by the check (`VP_SECOND_EQUATION`): the load discharges `go`'s definedness, whose
/// right-hand side is `vp(s(z))`, on kk:t397-functional-attribute-alone's `functional-axiom`
/// alone, since `functional{}()` is the only thing that gives `vp(s(z))` a value. So the
/// discharge marks `go`, and the step by `go` asks the reading where it uses it: a default run
/// records `functional-axiom`, a strict run stops at `go` naming the parameter. The contrast is
/// the same definition with `vp`'s one value written (F1): the sentence states it, `go` is
/// discharged with nothing marked, and neither mode asks the reading at `go`.
#[test]
fn a_discharge_resting_on_a_functional_alone_head_is_recorded_and_strict_stops_at_it() {
    let alone = definition_with("anywhere{}(), functional{}()", VP_SECOND_EQUATION);
    assert_eq!(alone.load_readings(), []);
    // `late`'s `vp(X)` too: with `vp` withdrawn no equation is applied at load, and the reading
    // gives `vp(X)` a value at every `X`.
    assert_eq!(functional_rested_rules(&alone), ["go", "late"]);
    assert_eq!(rested_rules(&alone), Vec::<String>::new());
    let default = run(&alone, ReadingMode::Default);
    assert_eq!(trace(&default), ["go"], "{default:#?}");
    assert!(
        default.readings().contains(&FUNCTIONAL_AXIOM),
        "{default:#?}"
    );
    let strict = run(&alone, ReadingMode::Strict);
    assert_eq!(strict.readings(), [], "{strict:#?}");
    assert_eq!(trace(&strict), Vec::<&str>::new(), "{strict:#?}");
    assert!(
        matches!(
            &strict.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                if rule_id == "go" && *points == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
        ),
        "{strict:#?}"
    );

    // `late`, marked too: its step by `hold(s(z))` asks the reading as `go`'s does.
    let late = run_from(&alone, "hold{}(s{}(z{}()))", ReadingMode::Default);
    assert_eq!(late.readings(), [FUNCTIONAL_AXIOM], "{late:#?}");
    let strict_late = run_from(&alone, "hold{}(s{}(z{}()))", ReadingMode::Strict);
    assert!(
        matches!(
            &strict_late.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                if rule_id == "late" && *points == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
        ),
        "{strict_late:#?}"
    );
    // A run from `vp(s(z))` itself, which no discharge covers: its definedness is asked at the
    // start (`definedness::apply_ceil_equation`), recorded in default mode, a strict stop there.
    let from_vp = run_from(&alone, "vp{}(s{}(z{}()))", ReadingMode::Default);
    assert_eq!(from_vp.readings(), [FUNCTIONAL_AXIOM], "{from_vp:#?}");
    let strict_from_vp = run_from(&alone, "vp{}(s{}(z{}()))", ReadingMode::Strict);
    assert!(
        matches!(
            &strict_from_vp.halt_reason,
            HaltReason::Simplification(SimplificationError::OpenPoint { points, .. })
                if *points == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
        ),
        "{strict_from_vp:#?}"
    );
    let written = definition_with(
        "anywhere{}(), functional{}()",
        &format!("{VP_SECOND_EQUATION}{VP_ONE_VALUE}"),
    );
    assert_eq!(functional_rested_rules(&written), Vec::<String>::new());
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let leaf = run(&written, mode);
        assert_eq!(trace(&leaf), ["go"], "{mode:?}: {leaf:#?}");
        assert!(
            !leaf.readings().contains(&FUNCTIONAL_AXIOM),
            "{mode:?}: {leaf:#?}"
        );
    }
}

/// The text of a next axiom `\implies(a, \next(b))` beside the rewrite axiom `a => b`, `a`'s one
/// value written (F1), `b` declared with `b_attributes` and the sentences `sentences`.
fn next_axiom_text(b_attributes: &str, sentences: &str) -> String {
    format!(
        r"[]
module M
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} []
  symbol b{{}}() : SortS{{}} [{b_attributes}]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, a{{}}())) []
{sentences}
  axiom{{}} \rewrites{{SortS{{}}}} (a{{}}(), b{{}}()) []
  axiom{{}} \implies{{SortS{{}}}} (a{{}}(), \next{{SortS{{}}}} (b{{}}())) []
endmodule []
"
    )
}

/// The load shows a next axiom entailed by the rewrite axiom of its sides only where `\ceil(b)`
/// holds in every reading: the refusal or its absence is the load's own conclusion, kept past
/// every run, which no run records a reading on (`open_point::rests_on_functional_axiom`).
/// With `b` written `functional{}()` and no sentence stating its one value, the discharge of
/// `a => b`'s definedness rests on kk:t397-functional-attribute-alone's `functional-axiom`
/// (marked on the rule, for a step to ask), and under `stated-laws-only` `b` may denote nothing,
/// so the next axiom is refused as not shown entailed, naming that cause. The contrast differs
/// only in `b`'s written one value (F1), which states `\ceil(b)` in every reading: the load
/// accepts it. Before this pin the load accepted the first text on the unrecorded reading.
#[test]
fn a_next_axiom_whose_right_side_is_defined_on_the_functional_reading_alone_is_refused() {
    let load = |text: String| {
        let syntax = parse_definition(&text).expect("the text parses");
        BackendDefinition::internalize(&syntax, "M")
    };
    let refusal = load(next_axiom_text("functional{}()", ""))
        .expect_err("the load does not show the next axiom entailed");
    assert!(
        matches!(
            refusal,
            DefinitionError::Axiom(AxiomError::NextNotEntailed(
                NextNotEntailed::RightSideNotShownDefined
            ))
        ),
        "{refusal}"
    );
    let b_one_value =
        r"  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, b{}())) []";
    let written = load(next_axiom_text("functional{}()", b_one_value));
    assert!(written.is_ok(), "{:?}", written.err());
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
    let leaves = leaves_from(&stated, subject, ReadingMode::Strict);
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
    // Kompile's constructor sentences, as in [`definition`].
    let syntax = with_constructor_axioms(parse_definition(&source).expect("the fixture parses"));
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
    // The default leaf `m(s(z))`, an end, also records the count of its constructor
    // (kk:t400-ctor-functional, asked at an end, ruling a8), no load reading: `ran`.
    // Re-recorded (ruling a8).
    for (attributes, recorded, ran) in [
        (
            PLAIN_VALUE_PRODUCTION,
            vec![IS_VALUE],
            vec![IS_VALUE, ONE_VALUE],
        ),
        (
            "total{}(), anywhere{}(), value-production{}()",
            vec![IS_VALUE, STATES_NOTHING],
            vec![IS_VALUE, ONE_VALUE, STATES_NOTHING],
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
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                    if rule_id == "deny" && *points == OpenPoint::ANYWHERE_PRODUCTION_VALUE
            ),
            "{attributes}: {strict:#?}"
        );

        let default = run_from(&definition, "probe{}()", ReadingMode::Default);
        assert_eq!(default.readings(), ran, "{default:#?}");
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
        RequestAnswer::Open(OpenPoint::ANYWHERE_PRODUCTION_VALUE.into())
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
/// be an instance of `pair(X, X)`. A default-mode run takes the reading where it uses it and
/// records it on the leaf; a strict run stops there, taking no reading (the
/// `open(constructor-term-value-count)` halt). `twice`, which writes its binding twice, is no
/// such step: `pair(P, P)` holds `pair(x, x)` at each element `x` of the binding `P` in every
/// reading, and a step states only that each successor is among its right side's elements, so
/// the step rests on no count (ruling a8, which sites ask t400: the end, not the step); the
/// strict run takes it and stops at `same`, whose left side reads the two occurrences as one.
/// The load records nothing (ruling a8: a reading is recorded where an answer rests on it,
/// nowhere else). A written one-value sentence does not settle the count either (ruling a8
/// (ii)): `m` with its sentence written, and `yes`, rest on `one-value` where repeated.
#[test]
fn a_step_reading_a_constructor_term_as_one_element_records_one_value() {
    let open = value_count_definition("", "");
    assert_eq!(open.load_readings(), []);
    for (subject, steps, strict_steps) in [
        ("pair{}(m{}(z{}()), m{}(z{}()))", vec!["same"], vec![]),
        ("dup{}(m{}(z{}()))", vec!["twice", "same"], vec!["twice"]),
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
        assert_eq!(trace(&strict), strict_steps, "{subject}: {strict:#?}");
        // The left side's repetition stops the strict run at `same`, naming the point.
        assert!(
            matches!(
                &strict.halt_reason,
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                    if rule_id == "same" && *points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
            ),
            "{subject}: {strict:#?}"
        );
    }
    // A written one-value sentence (form F1) of a selected constructor states its at-least part
    // alone under `at-least-one`, so a repeated `yes()` (F1 written), or `m(z)` with its sentence
    // written, rests on `one-value` all the same (ruling a8 (ii)): the default run records it,
    // the strict run stops at the first step that reads the repetition as one element.
    let stated = value_count_definition("", M_ONE_VALUE);
    for (definition, subject, steps, stop) in [
        (&open, "dup{}(yes{}())", vec!["twice", "same"], "same"),
        (
            &stated,
            "pair{}(m{}(z{}()), m{}(z{}()))",
            vec!["same"],
            "same",
        ),
        (&stated, "dup{}(m{}(z{}()))", vec!["twice", "same"], "same"),
    ] {
        let default = run_from(definition, subject, ReadingMode::Default);
        assert_eq!(trace(&default), steps, "{subject}: {default:#?}");
        assert_eq!(default.readings(), [ONE_VALUE], "{subject}: {default:#?}");
        let strict = run_from(definition, subject, ReadingMode::Strict);
        assert_eq!(strict.readings(), [], "{subject}: {strict:#?}");
        assert!(
            matches!(
                &strict.halt_reason,
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                    if rule_id == stop && *points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
            ),
            "{subject}: {strict:#?}"
        );
    }
}

/// At a constructor also declared `functional{}()` with no one-value sentence written, in
/// kk:t400-ctor-functional's reach, its at most one value holds under kk:t397's
/// `functional-axiom` or kk:t400's `one-value`, either sufficing (ruling a8 2026-12-02: the pair
/// comes from the symbol, so it holds at every site that asks the count): a default-mode run
/// records both, and a strict run stops at the pair's two points together (the stop is the
/// joint set, `open_point::answer_either`). The stop is at `same`, whose left side reads
/// `m(z())`'s two occurrences as one element; `twice`, which writes its binding twice, rests on
/// no count (ruling a8, which sites ask t400: the end, not the step). `m(z())` is one element
/// only where `z()` is one too: `z` is selected, and its written F1 sentence states its at-least
/// part alone under `at-least-one` (ruling a8 (ii)), so the same repetition also rests on
/// kk:t400's `one-value` at `z`.
#[test]
fn a_functional_constructor_rests_on_either_reading_of_the_pair_where_its_one_value_is_used() {
    let functional = value_count_definition(", functional{}()", "");
    assert_eq!(functional.load_readings(), []);
    let default = run_from(&functional, "dup{}(m{}(z{}()))", ReadingMode::Default);
    assert_eq!(trace(&default), ["twice", "same"], "{default:#?}");
    assert_eq!(
        default.readings(),
        [ONE_VALUE, FUNCTIONAL_AXIOM],
        "{default:#?}"
    );
    let strict = run_from(&functional, "dup{}(m{}(z{}()))", ReadingMode::Strict);
    assert!(
        matches!(
            &strict.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                if rule_id == "same" && *points == OpenPoints::of([
                    OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
                    OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
                ]).expect("two points")
        ),
        "{strict:#?}"
    );
    assert_eq!(trace(&strict), ["twice"], "{strict:#?}");
}
