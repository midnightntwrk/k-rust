//! The silent readings behind three rows of `registry_rows::BLOCKED`, each shown on a small
//! text: what krust answers at the row's point, and that it records nothing there. A row leaves
//! `BLOCKED` when krust's behaviour is changed to conform to a ruling; the test of that row
//! changes with it.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::matching::{FailReason, MatchMode, MatchResult, match_terms_in_definition};
use k_rust_backend::open_point::ReadingMode;
use k_rust_backend::rewrite::{ExecutionOptions, HaltReason, Pattern};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

fn load(sentences: &str) -> BackendDefinition {
    let source = format!("[]\nmodule MAIN\n{sentences}\nendmodule []\n");
    let syntax = parse_definition(&source).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

/// Each leaf of the run of `definition` from `initial` in reading mode `mode`: its halt, its
/// term, and how many diagnostics (parameter readings and marks included) its path carries.
fn leaves(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
) -> Vec<(bool, k_rust_backend::term::Term, usize)> {
    let result = crate::support::execute_checking_explore(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    );
    result
        .leaves
        .into_iter()
        .map(|leaf| {
            (
                matches!(leaf.halt_reason, HaltReason::Stuck),
                leaf.pattern.term,
                leaf.diagnostics.len(),
            )
        })
        .collect()
}

/// rewrite-free-set-variable (kk:t411-rewrite-free-set-variable): the rule `a(@X) => b(@X)`
/// loads, and the match binds `@X` to the one subterm `c()`, so `a(c())` has the one successor
/// `b(c())` and the run ends there, in both modes, recording nothing. Under outside-step the
/// axiom gives no step; under model-condition `b(c())` is a successor and `b(m)` for other `m`
/// is not excluded. krust's answer is model-condition's stated successor, read as the only one.
#[test]
fn a_left_side_set_variable_is_matched_as_one_element_recording_nothing() {
    let definition = load(
        r#"
  sort SortS{} []
  symbol a{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol b{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol c{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(a{}(@X:SortS{}), \top{SortS{}}()),
      \and{SortS{}}(b{}(@X:SortS{}), \top{SortS{}}())
  ) [label{}("sets")]
"#,
    );
    let successor = internal_term(&definition, "b{}(c{}())");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            leaves(&definition, "a{}(c{}())", mode),
            vec![(true, successor.clone(), 0)],
            "{mode:?}"
        );
    }
}

/// cell-below-its-collection (kk:t260-cell-collection-subsort, decided one-cell-collection):
/// at a cell collection's sort, with `XCell < XCellSet` written, `inj{XCell, XCellSet}(x())`
/// stays an injection, and a rule's match refutes a collection pattern against it: directly by
/// its root (`DifferentSymbols`, `term::head::compare_roots` reads an injection apart from a
/// collection), and under the injection into `KItem` by its sorts (`DifferentSorts`, a
/// collection is never the injection of a lesser sort's term, `may_be_injected_from`). Under
/// one-cell-collection both subjects are the collection `{x()}`, which the pattern
/// `XCellSetItem(C)` matches at `C = x()`; the refutation is apart's answer.
#[test]
fn a_cell_injected_into_its_collection_sort_is_refuted_by_a_collection_pattern() {
    let definition = load(
        r#"
  sort SortKItem{} []
  sort SortXCell{} []
  sort SortXsCell{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol x{}() : SortXCell{} [constructor{}(), functional{}(), cell{}()]
  symbol xs{}(SortXCellSet{}) : SortXsCell{} [constructor{}(), functional{}(), cell{}()]
  hooked-sort SortXCellSet{}
    [hook{}("SET.Set"), unit{}(cellSetUnit{}()), element{}(cellSetItem{}()),
     concat{}(cellSetConcat{}())]
  hooked-symbol cellSetUnit{}() : SortXCellSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol cellSetItem{}(SortXCell{}) : SortXCellSet{}
    [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol cellSetConcat{}(SortXCellSet{}, SortXCellSet{}) : SortXCellSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  axiom{R} \exists{R}(Value:SortXCellSet{},
      \equals{SortXCellSet{}, R}(Value:SortXCellSet{}, inj{SortXCell{}, SortXCellSet{}}(From:SortXCell{})))
      [subsort{SortXCell{}, SortXCellSet{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortXCell{}, SortKItem{}}(From:SortXCell{})))
      [subsort{SortXCell{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortXCellSet{}, SortKItem{}}(From:SortXCellSet{})))
      [subsort{SortXCellSet{}, SortKItem{}}()]
"#,
    );
    let outcome = |pattern: &str, subject: &str| {
        match_terms_in_definition(
            MatchMode::Rewrite,
            &definition,
            &internal_term(&definition, pattern),
            &internal_term(&definition, subject),
        )
    };
    let direct = outcome(
        "cellSetItem{}(C:SortXCell{})",
        "inj{SortXCell{}, SortXCellSet{}}(x{}())",
    );
    assert!(
        matches!(direct, MatchResult::Failed(FailReason::DifferentSymbols(_))),
        "{direct:?}"
    );
    let under_kitem = outcome(
        "inj{SortXCellSet{}, SortKItem{}}(cellSetItem{}(C:SortXCell{}))",
        "inj{SortXCell{}, SortKItem{}}(x{}())",
    );
    assert!(
        matches!(
            under_kitem,
            MatchResult::Failed(FailReason::DifferentSorts(..))
        ),
        "{under_kitem:?}"
    );
}

/// float-abs-zero (pending): `absFloat` of either zero is `+0.0` (its sign bit is clear) at
/// binary64 and binary32, in both modes, with no mark and no reading. K's text states the
/// value 0 at both zeros and no sign (kk:t143-float-special-operands).
#[test]
fn absolute_value_of_a_zero_is_positive_zero_unmarked() {
    let definition = load(
        r#"
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  hooked-symbol absFloat{}(SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}("FLOAT.abs")]
  hooked-symbol signFloat{}(SortFloat{}) : SortBool{} [function{}(), total{}(), hook{}("FLOAT.sign")]
  sort SortC{} []
  symbol go{}(SortFloat{}) : SortC{} [constructor{}()]
  symbol done{}(SortBool{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(go{}(F:SortFloat{}), \top{SortC{}}()),
      \and{SortC{}}(done{}(signFloat{}(absFloat{}(F:SortFloat{}))), \top{SortC{}}())
  ) [label{}("go")]
"#,
    );
    let positive = internal_term(&definition, r#"done{}(\dv{SortBool{}}("false"))"#);
    for zero in ["0.0", "-0.0", "0.0f", "-0.0f"] {
        let initial = format!(r#"go{{}}(\dv{{SortFloat{{}}}}("{zero}"))"#);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                leaves(&definition, &initial, mode),
                vec![(true, positive.clone(), 0)],
                "{zero} {mode:?}"
            );
        }
    }
}
