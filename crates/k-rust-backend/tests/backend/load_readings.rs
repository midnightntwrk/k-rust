//! A definition's load records the readings of KCore's open parameters its theory rests on
//! (`BackendDefinition::load_readings`), and every run over it takes them before its first step:
//! an execution's and a search's leaves, a proof's and a request's readings
//! (`open_point::take_load_readings`).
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
    proof::{ProofOptions, ProofResult, ProofStatus, prove_claim},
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
/// `vp(s(z))`, and the claim `go-claim` states that `start` reaches it.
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

fn start(definition: &BackendDefinition) -> Pattern {
    Pattern {
        term: internal_term(definition, "start{}()"),
        constraints: Vec::new(),
    }
}

/// The leaves of the run of `definition` from `start` in `mode`.
fn leaves(definition: &BackendDefinition, mode: ReadingMode) -> Vec<ExecutionLeaf> {
    crate::support::execute_checking_explore(
        definition,
        start(definition),
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &NoSolver,
    )
    .leaves
}

/// The one leaf of the run of `definition` from `start` in `mode`.
fn run(definition: &BackendDefinition, mode: ReadingMode) -> ExecutionLeaf {
    let leaves = leaves(definition, mode);
    let [leaf] = <[ExecutionLeaf; 1]>::try_from(leaves.clone())
        .unwrap_or_else(|_| panic!("{mode:?}: one leaf: {leaves:#?}"));
    leaf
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
    let emitted = definition(EMITTED_VALUE_PRODUCTION);
    assert_eq!(emitted.load_readings(), [IS_VALUE]);
    assert!(go_is_discharged(&emitted));
    let plain = definition(ANYWHERE_ONLY);
    assert_eq!(plain.load_readings(), []);
    assert!(!go_is_discharged(&plain));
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

/// Strict mode takes no reading of the definition's load and does not stop for it: the run
/// reaches the same leaf as in default mode, through the rule whose definedness the load
/// discharged under `is-value`, names no open point and records nothing; the proof records
/// nothing either and has the default proof's status. So a strict answer may rest on the reading
/// without naming it (the load's verdicts are made before any run, and no run withdraws them).
#[test]
fn a_strict_run_over_the_definition_names_nothing_and_stops_nowhere() {
    let marked = definition(PLAIN_VALUE_PRODUCTION);
    let default = run(&marked, ReadingMode::Default);
    let strict = run(&marked, ReadingMode::Strict);
    assert_eq!(strict.readings(), [], "{strict:#?}");
    assert_eq!(strict.pattern, default.pattern, "{strict:#?}");
    assert_eq!(
        std::mem::discriminant(&strict.halt_reason),
        std::mem::discriminant(&default.halt_reason),
        "{strict:#?}"
    );
    // The run steps by `go` to the irreducible `vp(s(z))`, then cannot refute `go`'s match
    // there without a solver (a plain head is not free, `kk:t490`): that undecided match is its
    // halt, not an open point.
    assert_eq!(
        strict
            .trace
            .iter()
            .map(|entry| entry.unique_id.as_str())
            .collect::<Vec<_>>(),
        ["go"],
        "{strict:#?}"
    );
    assert!(
        matches!(
            &strict.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::Smt { rule_id, .. }) if rule_id == "go"
        ),
        "{strict:#?}"
    );
    let default_proof = prove(&marked, ReadingMode::Default);
    let strict_proof = prove(&marked, ReadingMode::Strict);
    assert_eq!(strict_proof.readings, [], "{strict_proof:#?}");
    // Without a solver the claim's implication is left undecided in both modes; the strict
    // proof names no open point for it.
    assert_eq!(
        strict_proof.status,
        ProofStatus::Indeterminate,
        "{strict_proof:#?}"
    );
    assert_eq!(
        strict_proof.status, default_proof.status,
        "{strict_proof:#?}"
    );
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
