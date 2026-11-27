//! A definition's load records the readings of KCore's open parameters its theory rests on
//! (`BackendDefinition::load_readings`), and every default-mode run over it takes them before
//! its first step: an execution's and a search's leaves, a proof's and a request's readings
//! (`open_point::take_load_readings`). A strict run stops, and an Explore run that does not
//! assign the parameter needs it, at each step that rests on the reading
//! (`open_point::rests_on_load_reading`), and only there.
//!
//! The one such reading is `kk:t491-anywhere-production-value#is-value`: an irreducible
//! application of a `value-production` head whose definedness no written sentence states is
//! defined (`BackendDefinition::irreducible_application_is_defined`), which the load's discharge
//! of rewrite-rule definedness and every run's `\ceil` decisions read. Its source is the
//! catalogue entry `kk:t491-anywhere-production-value`; its default is pending KCore's registry
//! row, and until that row lands krust records it under the orchestrator's ruling (c) of
//! 2026-11-27.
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
        GapCause, OpenPoint, Parameter, ParameterReading, ReadingMode, RequestAnswer, read_request,
    },
    proof::{
        ProofIndeterminateReason, ProofLeafOutcome, ProofOptions, ProofResult, ProofStatus,
        prove_claim,
    },
    rewrite::{ExecutionLeaf, ExecutionOptions, HaltReason, IndeterminateReason, Pattern},
    search::{IncompleteSearch, SearchOptions, search_graph},
    simplify::SimplificationOptions,
    smt::NoSolver,
};
use k_rust_kore::kore::parser::parse_definition;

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
    crate::support::execute_checking_explore(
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
/// too. Over the contrast none of them carries any reading.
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
        !unmarked.is_empty() && unmarked.iter().all(|leaf| leaf.readings().is_empty()),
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
    assert_eq!(searched.readings, [], "{searched:#?}");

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
    let avoiding = run_from(&marked, "begin{}()", ReadingMode::Strict);
    assert_eq!(avoiding.readings(), [], "{avoiding:#?}");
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

/// An Explore run that assigns no reading of `anywhere-production-value` needs it at the step
/// by `go` (the run from `start`), and needs nothing where it meets no step resting on it (the
/// run from `begin`, and the contrast definition, where `go`'s discharge rests on no reading).
#[test]
fn an_explore_run_needs_the_parameter_where_a_step_rests_on_it() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    let explore = |definition: &BackendDefinition, subject: &str| {
        crate::support::execute_explored(
            definition,
            from(definition, subject),
            ExecutionOptions::default(),
            &[],
        )
    };
    let (result, needed, gaps) = explore(&marked, "start{}()");
    assert_eq!(
        (needed, gaps),
        (Some(OpenPoint::ANYWHERE_PRODUCTION_VALUE), vec![]),
        "{result:#?}"
    );
    let (result, needed, gaps) = explore(&marked, "begin{}()");
    assert_eq!((needed, gaps), (None, vec![]), "{result:#?}");
    let plain = definition(ANYWHERE_ONLY);
    let (result, needed, gaps) = explore(&plain, "start{}()");
    assert_eq!((needed, gaps), (None, vec![]), "{result:#?}");
}

/// An Explore run that assigns `is-value` takes it, as default mode does; one that assigns the
/// mutant `may-denote-nothing` records a gap at the parameter, since the load decided its
/// verdicts under the default only, and takes no reading. Over the contrast neither records
/// anything.
#[test]
fn an_explore_run_assigning_the_mutant_records_a_gap() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    let explore = |definition: &BackendDefinition, reading: &str| {
        crate::support::execute_explored(
            definition,
            start(definition),
            ExecutionOptions::default(),
            &[("anywhere-production-value", reading)],
        )
    };
    let (result, needed, gaps) = explore(&marked, "is-value");
    assert_eq!((needed, gaps), (None, vec![]), "{result:#?}");
    assert!(
        result
            .leaves
            .iter()
            .all(|leaf| leaf.readings() == [IS_VALUE]),
        "{result:#?}"
    );
    let (result, needed, gaps) = explore(&marked, "may-denote-nothing");
    assert_eq!(needed, None, "{result:#?}");
    assert_eq!(
        gaps.iter()
            .map(|gap| (gap.point, gap.reading, gap.cause))
            .collect::<Vec<_>>(),
        [(
            OpenPoint::ANYWHERE_PRODUCTION_VALUE,
            "may-denote-nothing",
            GapCause::NotComputed
        )],
        "{result:#?}"
    );
    assert!(
        result.leaves.iter().all(|leaf| leaf.readings().is_empty()),
        "{result:#?}"
    );
    let plain = definition(ANYWHERE_ONLY);
    let (result, needed, gaps) = explore(&plain, "may-denote-nothing");
    assert_eq!((needed, gaps), (None, vec![]), "{result:#?}");
}
