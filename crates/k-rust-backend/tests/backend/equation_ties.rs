//! Two function equations of one priority group that both apply at one application and state
//! values that share no element, one of which has an element: the application has no allowed
//! denotation, and the text no model (kk:t836-written-facts-no-denotation [ruling], clause (a);
//! for `owise` equations alone, kk:t210-eq-several-owise [ruling]). The scan records the tie as a
//! contradicted claim (`path_facts::ContradictedTie`) instead of taking the first equation's
//! value silently. Each case that records none is the contrast of one that does, differing only
//! in the cause named.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::open_point::ReadingMode;
use k_rust_backend::rewrite::Pattern;
use k_rust_backend::rewrite::{ExecutionOptions, ExecutionResult};
use k_rust_backend::term::Term;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

const MODES: [ReadingMode; 2] = [ReadingMode::Default, ReadingMode::Strict];

/// The constants a, b, c and d, each with `constructor{}()` and a written one-value sentence, and
/// f, a function; `apart` adds the written sentences that no two constants share an element.
/// The run is `d => f(a)`.
fn text(apart: bool, equations: &str) -> BackendDefinition {
    let constants = ["a", "b", "c", "d"];
    let mut source = String::from("[]\nmodule M\n  sort SortS{} []\n");
    for constant in constants {
        source.push_str(&format!(
            "  symbol Lbl{constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
        ));
    }
    source.push_str("  symbol Lblf{}(SortS{}) : SortS{} [function{}()]\n");
    for constant in constants {
        source.push_str(&format!(
            "  axiom{{R}} \\exists{{R}} (Val:SortS{{}}, \\equals{{SortS{{}}, R}} (Val:SortS{{}}, \
             Lbl{constant}{{}}())) [functional{{}}()]\n"
        ));
    }
    if apart {
        for (index, left) in constants.iter().enumerate() {
            for right in &constants[index + 1..] {
                source.push_str(&format!(
                    "  axiom{{}} \\not{{SortS{{}}}} (\\and{{SortS{{}}}} (Lbl{left}{{}}(), \
                     Lbl{right}{{}}())) [constructor{{}}()]\n"
                ));
            }
        }
    }
    source.push_str(equations);
    source
        .push_str("  axiom{} \\rewrites{SortS{}} (Lbld{}(), Lblf{}(Lbla{}())) []\nendmodule []\n");
    load(&source)
}

fn load(source: &str) -> BackendDefinition {
    let syntax = parse_definition(source).expect("the text parses");
    BackendDefinition::internalize(&syntax, "M").expect("the text loads")
}

/// `f(X0) = rhs` where X0 is in `premise`'s set, with the attributes `attributes`.
fn equation(premise: &str, rhs: &str, attributes: &str) -> String {
    format!(
        "  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\top{{R}} (), \\and{{R}} (\\in{{SortS{{}}, R}} \
         (X0:SortS{{}}, Lbl{premise}{{}}()), \\top{{R}} ())), \\equals{{SortS{{}}, R}} \
         (Lblf{{}}(X0:SortS{{}}), \\and{{SortS{{}}}} ({rhs}, \\top{{SortS{{}}}} ()))) \
         [{attributes}]\n"
    )
}

fn run(definition: &BackendDefinition, mode: ReadingMode) -> ExecutionResult {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, "Lbld{}()"),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
}

/// The ties the run recorded: the application, the two values, whether the group is of `owise`
/// equations alone, and whether the record is ground. A claim of another kind fails the test.
fn ties(result: &ExecutionResult) -> Vec<(Term, [Term; 2], bool, bool)> {
    result
        .contradicted_claims
        .iter()
        .map(|claim| {
            let tie = claim
                .equation_tie()
                .unwrap_or_else(|| panic!("a claim of another kind: {claim:#?}"));
            (
                tie.application.clone(),
                tie.values.clone(),
                tie.owise,
                claim.ground,
            )
        })
        .collect()
}

fn the_tie(definition: &BackendDefinition, owise: bool) -> Vec<(Term, [Term; 2], bool, bool)> {
    vec![(
        internal_term(definition, "Lblf{}(Lbla{}())"),
        [
            internal_term(definition, "Lblb{}()"),
            internal_term(definition, "Lblc{}()"),
        ],
        owise,
        true,
    )]
}

/// The readings the run's leaves recorded, each `parameter#reading`.
fn readings(result: &ExecutionResult) -> Vec<String> {
    let mut readings = result
        .leaves
        .iter()
        .flat_map(|leaf| leaf.readings())
        .map(|reading| format!("{}#{}", reading.parameter, reading.reading))
        .collect::<Vec<_>>();
    readings.sort();
    readings.dedup();
    readings
}

/// Two unmarked equations (one number, 50) both apply at a and state b and c, which written
/// sentences make apart: a ground tie in either mode, named as t836's (not `owise`), taking no
/// reading. Contrast: the same two equations with one value, b, record nothing: equal values
/// are one set.
#[test]
fn an_unmarked_tie_of_written_apart_values_is_recorded() {
    let tie = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation("a", "Lblc{}()", "")),
    );
    let agree = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation("a", "Lblb{}()", "")),
    );
    for mode in MODES {
        let result = run(&tie, mode);
        assert_eq!(ties(&result), the_tie(&tie, false), "{mode:?}");
        assert_eq!(readings(&result), Vec::<String>::new(), "{mode:?}");
        assert_eq!(ties(&run(&agree, mode)), [], "{mode:?}");
    }
}

/// Two `owise` equations, alone at their number, both apply at a with apart values: the tie is
/// one of `owise` equations alone (kk:t210-eq-several-owise). Contrast: an unmarked sibling
/// beside the first `owise` equation is of another group (50 against 200) and is tried first,
/// so f(a) is its value and no tie is recorded.
#[test]
fn an_owise_tie_is_recorded_as_one_of_owise_equations() {
    let tie = text(
        true,
        &(equation("a", "Lblb{}()", "owise{}()") + &equation("a", "Lblc{}()", "owise{}()")),
    );
    let other_group = text(
        true,
        &(equation("a", "Lblb{}()", "owise{}()") + &equation("a", "Lblc{}()", "")),
    );
    for mode in MODES {
        assert_eq!(ties(&run(&tie, mode)), the_tie(&tie, true), "{mode:?}");
        let result = run(&other_group, mode);
        assert_eq!(ties(&result), [], "{mode:?}");
        assert_eq!(
            result
                .leaves
                .iter()
                .map(|leaf| leaf.pattern.term.clone())
                .collect::<Vec<_>>(),
            [internal_term(&other_group, "Lblc{}()")],
            "{mode:?}"
        );
    }
}

/// A sibling whose premise does not hold at the argument (X0 in d, at a) does not apply, and
/// states nothing there: no tie. Contrast: the same sibling with its premise at a is the tie of
/// `an_unmarked_tie_of_written_apart_values_is_recorded`. A sibling of a smaller number
/// (priority 40) restricts the other, so only it applies: no tie either.
#[test]
fn a_sibling_that_does_not_apply_or_ranks_first_records_no_tie() {
    let not_applying = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation("d", "Lblc{}()", "")),
    );
    let ranked = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation("a", "Lblc{}()", "priority{}(\"40\")")),
    );
    for mode in MODES {
        assert_eq!(ties(&run(&not_applying, mode)), [], "{mode:?}");
        assert_eq!(ties(&run(&ranked, mode)), [], "{mode:?}");
    }
}

/// b and c apart by `constructor{}()` alone (no written apart sentence), neither heading an
/// equation: every reading of kk:t396-ctor-attribute-alone states two such constructors apart
/// (its (4) leaves open only no junk and constructors a sentence equates; a8's correction of
/// 2026-12-01), so the tie is recorded in strict mode as in default mode, and no reading is
/// taken.
#[test]
fn a_tie_apart_by_the_constructor_attribute_alone_is_recorded_in_both_modes() {
    let tie = text(
        false,
        &(equation("a", "Lblb{}()", "") + &equation("a", "Lblc{}()", "")),
    );
    for mode in MODES {
        let result = run(&tie, mode);
        assert_eq!(ties(&result), the_tie(&tie, false), "{mode:?}");
        assert_eq!(readings(&result), Vec::<String>::new(), "{mode:?}");
    }
}
