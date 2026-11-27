//! The silent readings behind rows of `registry_rows::BLOCKED`, each shown on a small
//! text: what krust answers at the row's point, and that it records nothing there. A row leaves
//! `BLOCKED` when krust's behaviour is changed to conform to a ruling; the test of that row
//! changes with it, and shows the conforming behaviour.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::matching::{FailReason, MatchMode, MatchResult, match_terms_in_definition};
use k_rust_backend::open_point::{OpenPoint, ParameterReading, ReadingMode};
use k_rust_backend::rewrite::{
    ExecutionBranchMode, ExecutionLeaf, ExecutionOptions, HaltReason, IndeterminateReason, Pattern,
};
use k_rust_backend::search::{IncompleteSearch, SearchOptions, SearchType, search_graph};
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

/// The symbols of the rewrite-free-set-variable texts, and `rules`, one rewrite axiom per line
/// of `left => right` over the variable spelling `variable` (`@X` or `X`).
fn set_variable_text(rules: &[(&str, &str)], variable: &str) -> BackendDefinition {
    let mut sentences = String::from(
        r#"
  sort SortS{} []
  symbol a{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol b{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol c{}() : SortS{} [constructor{}(), functional{}()]
  symbol d{}() : SortS{} [constructor{}(), functional{}()]
  symbol z{}() : SortS{} [constructor{}(), functional{}()]
  symbol f{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol g{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
"#,
    );
    for (index, (left, right)) in rules.iter().enumerate() {
        let x = format!("{variable}:SortS{{}}");
        sentences.push_str(&format!(
            "  axiom{{}} \\rewrites{{SortS{{}}}}(\n      \\and{{SortS{{}}}}({}, \\top{{SortS{{}}}}()),\n      \\and{{SortS{{}}}}({}, \\top{{SortS{{}}}}())\n  ) [label{{}}(\"rule{index}\")]\n",
            left.replace("X", &x),
            right.replace("X", &x),
        ));
    }
    load(&sentences)
}

/// The leaves of the run of `definition` from `initial` in reading mode `mode`.
fn run(definition: &BackendDefinition, initial: &str, mode: ReadingMode) -> Vec<ExecutionLeaf> {
    crate::support::execute_checking_explore(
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
    )
    .leaves
}

/// Whether `reason` is the point of the registry row rewrite-free-set-variable.
fn names_set_variable_row(reason: &IndeterminateReason) -> bool {
    matches!(
        reason,
        IndeterminateReason::OpenPoint { point, .. }
            if *point == OpenPoint::REWRITE_FREE_SET_VARIABLE
            && point.parameter == "rewrite-free-set-variable"
    )
}

/// The reading `rewrite-free-set-variable#model-condition`.
const MODEL_CONDITION: ParameterReading = ParameterReading {
    parameter: "rewrite-free-set-variable",
    reading: "model-condition",
};

/// rewrite-free-set-variable (kk:t411-rewrite-free-set-variable, decided model-condition): the
/// diagonal step `a(c()) => b(c())`, `@X` bound to the matched singleton, is in every model, so
/// a run in default mode takes it, recording `model-condition` on the leaf `b(c())`. Other models
/// add cross edges (`a(n) => b(m)`, witnessed by `@X = {n, m}`), so `b(c())` is not every
/// successor: beside it the run ends `a(c())` as an `Indeterminate` leaf naming the row, and no
/// answer claims the step's successor set complete. A strict run takes no reading and stops at
/// the point with no successor. Contrast: through `a(X) => b(X)`, an element variable, `b(c())`
/// is the one successor, with nothing open and nothing recorded; and `a(@X)` is refuted at
/// `b(c())`, where no valuation of `@X` matches it.
#[test]
fn a_left_side_set_variable_steps_to_its_diagonal_beside_an_open_alternative() {
    let sets = set_variable_text(&[("a{}(X)", "b{}(X)")], "@X");
    let initial = internal_term(&sets, "a{}(c{}())");
    let diagonal = internal_term(&sets, "b{}(c{}())");
    let leaves = run(&sets, "a{}(c{}())", ReadingMode::Default);
    assert_eq!(leaves.len(), 2, "{leaves:#?}");
    let successor = leaves
        .iter()
        .find(|leaf| leaf.pattern.term == diagonal)
        .unwrap_or_else(|| panic!("the diagonal successor is a leaf: {leaves:#?}"));
    assert!(
        matches!(successor.halt_reason, HaltReason::Stuck),
        "{successor:#?}"
    );
    assert!(
        successor.readings().contains(&MODEL_CONDITION),
        "{successor:#?}"
    );
    let open = leaves
        .iter()
        .find(|leaf| leaf.pattern.term == initial)
        .unwrap_or_else(|| panic!("the open alternative is a leaf: {leaves:#?}"));
    assert!(
        matches!(&open.halt_reason, HaltReason::Indeterminate(reason) if names_set_variable_row(reason)),
        "{open:#?}"
    );
    assert!(open.readings().contains(&MODEL_CONDITION), "{open:#?}");

    let strict = run(&sets, "a{}(c{}())", ReadingMode::Strict);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if leaf.pattern.term == initial
                && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason) if names_set_variable_row(reason))
                && leaf.readings().is_empty()
        ),
        "{strict:#?}"
    );

    let refuted = run(&sets, "b{}(c{}())", ReadingMode::Default);
    assert!(
        matches!(
            refuted.as_slice(),
            [leaf] if leaf.pattern.term == diagonal
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.diagnostics.is_empty()
        ),
        "{refuted:#?}"
    );

    let elements = set_variable_text(&[("a{}(X)", "b{}(X)")], "X");
    let exact = run(&elements, "a{}(c{}())", ReadingMode::Default);
    assert!(
        matches!(
            exact.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&elements, "b{}(c{}())")
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.diagnostics.is_empty()
        ),
        "{exact:#?}"
    );
}

/// Stopping at branches, the step from `a(c())` through `a(@X) => b(@X)` is no branch point: its
/// open alternative stands for further successors of the same instances, not for instances the
/// diagonal candidate leaves over, so the run goes on to `b(c())` and ends the alternative as
/// the same `Indeterminate` leaf a run exploring all paths ends it with. The leaves are those of
/// that run, the open one first, so the path's own leaf is the last.
#[test]
fn stopping_at_branches_a_set_variable_step_goes_on_beside_its_open_alternative() {
    let sets = set_variable_text(&[("a{}(X)", "b{}(X)")], "@X");
    let initial = internal_term(&sets, "a{}(c{}())");
    let diagonal = internal_term(&sets, "b{}(c{}())");
    let stopping = crate::support::execute_checking_explore(
        &sets,
        Pattern {
            term: initial.clone(),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: ReadingMode::Default,
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves;
    let [open, path] = stopping.as_slice() else {
        panic!("an open leaf and the path's leaf: {stopping:#?}");
    };
    assert_eq!(open.pattern.term, initial, "{stopping:#?}");
    assert!(
        matches!(&open.halt_reason, HaltReason::Indeterminate(reason) if names_set_variable_row(reason)),
        "{open:#?}"
    );
    assert!(open.readings().contains(&MODEL_CONDITION), "{open:#?}");
    assert_eq!(path.pattern.term, diagonal, "{stopping:#?}");
    assert!(matches!(path.halt_reason, HaltReason::Stuck), "{path:#?}");
    assert!(path.readings().contains(&MODEL_CONDITION), "{path:#?}");
    let summary = |leaves: &[ExecutionLeaf]| {
        let mut summary = leaves
            .iter()
            .map(|leaf| {
                (
                    format!("{:?}", leaf.halt_reason),
                    format!("{:?}", leaf.pattern),
                    format!("{:?}", leaf.readings()),
                )
            })
            .collect::<Vec<_>>();
        summary.sort();
        summary
    };
    let exploring = run(&sets, "a{}(c{}())", ReadingMode::Default);
    assert_eq!(summary(&stopping), summary(&exploring));
}

/// A search for the states reachable from `a(c())` through `a(@X) => b(@X)` reaches `b(c())`
/// and not `z()`, but it is not complete: the open alternative, which stands for the cross edges
/// a model may add (`a(c()) => b(m)` for another `m`), is an incomplete entry naming
/// rewrite-free-set-variable, so "no path to `z()`" is withheld. Contrast: through
/// `a(X) => b(X)` the search is complete, and its states, `a(c())` and `b(c())`, are every
/// reachable one, so there "no path to `z()`" holds.
#[test]
fn a_search_past_a_set_variable_step_withholds_no_path() {
    let search = |definition: &BackendDefinition| {
        search_graph(
            definition,
            Pattern {
                term: internal_term(definition, "a{}(c{}())"),
                constraints: Vec::new(),
            },
            SearchOptions {
                search_type: SearchType::Star,
                ..SearchOptions::default()
            },
        )
    };
    let sets = set_variable_text(&[("a{}(X)", "b{}(X)")], "@X");
    let target = internal_term(&sets, "z{}()");
    let open = search(&sets);
    assert!(
        open.states
            .iter()
            .any(|state| state.pattern.term == internal_term(&sets, "b{}(c{}())")),
        "{open:#?}"
    );
    assert!(
        !open.states.iter().any(|state| state.pattern.term == target),
        "{open:#?}"
    );
    assert!(!open.is_complete(), "{open:#?}");
    assert!(
        open.incomplete.iter().any(|entry| matches!(
            entry,
            IncompleteSearch::Indeterminate { reason, .. } if names_set_variable_row(reason)
        )),
        "{open:#?}"
    );
    assert!(open.readings.contains(&MODEL_CONDITION), "{open:#?}");

    let elements = set_variable_text(&[("a{}(X)", "b{}(X)")], "X");
    let exact = search(&elements);
    assert!(exact.is_complete(), "{exact:#?}");
    assert_eq!(exact.states.len(), 2, "{exact:#?}");
    assert!(exact.readings.is_empty(), "{exact:#?}");
}

/// `f(@X, @X) => g(@X)` at `f(c(), d())`: no element valuation matches, but `@X = {c(), d()}`
/// does, so in some model `f(c(), d())` steps. The match is no refutation: the run gives no
/// successor and ends `f(c(), d())` as an `Indeterminate` leaf naming the row, with no `g` leaf
/// and no `Stuck` one. At `f(c(), c())` the diagonal `g(c())` is a leaf beside the open
/// alternative. Contrast: `f(X, X) => g(X)` at `f(c(), d())` is refuted, and `f(c(), d())` is
/// stuck, recording nothing.
#[test]
fn a_repeated_set_variable_without_a_diagonal_instance_is_open_not_refuted() {
    let sets = set_variable_text(&[("f{}(X, X)", "g{}(X)")], "@X");
    let subject = internal_term(&sets, "f{}(c{}(), d{}())");
    let open = run(&sets, "f{}(c{}(), d{}())", ReadingMode::Default);
    assert!(
        matches!(
            open.as_slice(),
            [leaf] if leaf.pattern.term == subject
                && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason) if names_set_variable_row(reason))
        ),
        "{open:#?}"
    );
    assert!(open[0].readings().contains(&MODEL_CONDITION), "{open:#?}");

    let diagonal = run(&sets, "f{}(c{}(), c{}())", ReadingMode::Default);
    assert_eq!(diagonal.len(), 2, "{diagonal:#?}");
    assert!(
        diagonal.iter().any(
            |leaf| leaf.pattern.term == internal_term(&sets, "g{}(c{}())")
                && matches!(leaf.halt_reason, HaltReason::Stuck)
        ),
        "{diagonal:#?}"
    );
    assert!(
        diagonal.iter().any(|leaf| matches!(
            &leaf.halt_reason,
            HaltReason::Indeterminate(reason) if names_set_variable_row(reason)
        )),
        "{diagonal:#?}"
    );

    let elements = set_variable_text(&[("f{}(X, X)", "g{}(X)")], "X");
    let refuted = run(&elements, "f{}(c{}(), d{}())", ReadingMode::Default);
    assert!(
        matches!(
            refuted.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&elements, "f{}(c{}(), d{}())")
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.diagnostics.is_empty()
        ),
        "{refuted:#?}"
    );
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
