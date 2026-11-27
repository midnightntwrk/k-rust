//! The silent readings behind rows of `registry_rows::BLOCKED`, each shown on a small text:
//! what krust answers at the row's point, and that it records nothing there. A row leaves
//! `BLOCKED` when krust's behaviour is changed to conform to a ruling; the test of that row
//! changes with it, and shows the ruling's answer (`cell-below-its-collection`, below).

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::matching::{MatchMode, MatchResult, match_terms_in_definition};
use k_rust_backend::open_point::ReadingMode;
use k_rust_backend::rewrite::{ExecutionOptions, HaltReason, Pattern};
use k_rust_backend::substitution::Substitution;
use k_rust_backend::unification::{UnificationResult, unify_term_pairs};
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

/// A `Set` cell collection `<xs>` of `<x>` instances (`x()` and `y()`), with the written subsort
/// sentences `XCell < XCellSet`, `XCell < KItem` and `XCellSet < KItem`, and rules that write a
/// cell where its collection stands (`put`) and read a one-instance collection (`take`).
const SET_CELLS: &str = r#"
  sort SortKItem{} []
  sort SortXCell{} []
  sort SortXsCell{} []
  sort SortTop{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol x{}() : SortXCell{} [constructor{}(), functional{}(), cell{}()]
  symbol y{}() : SortXCell{} [constructor{}(), functional{}(), cell{}()]
  symbol xs{}(SortXCellSet{}) : SortXsCell{} [constructor{}(), functional{}(), cell{}()]
  hooked-sort SortXCellSet{}
    [hook{}("SET.Set"), unit{}(cellSetUnit{}()), element{}(cellSetItem{}()),
     concat{}(cellSetConcat{}())]
  hooked-symbol cellSetUnit{}() : SortXCellSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol cellSetItem{}(SortXCell{}) : SortXCellSet{}
    [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol cellSetConcat{}(SortXCellSet{}, SortXCellSet{}) : SortXCellSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  symbol put{}(SortXCell{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  symbol take{}(SortXCellSet{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  symbol done{}(SortXCellSet{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  symbol got{}(SortXCell{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(Value:SortXCellSet{},
      \equals{SortXCellSet{}, R}(Value:SortXCellSet{}, inj{SortXCell{}, SortXCellSet{}}(From:SortXCell{})))
      [subsort{SortXCell{}, SortXCellSet{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortXCell{}, SortKItem{}}(From:SortXCell{})))
      [subsort{SortXCell{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortXCellSet{}, SortKItem{}}(From:SortXCellSet{})))
      [subsort{SortXCellSet{}, SortKItem{}}()]
  axiom{} \rewrites{SortTop{}}(
      \and{SortTop{}}(put{}(C:SortXCell{}), \top{SortTop{}}()),
      \and{SortTop{}}(done{}(inj{SortXCell{}, SortXCellSet{}}(C:SortXCell{})), \top{SortTop{}}())
  ) [label{}("put")]
  axiom{} \rewrites{SortTop{}}(
      \and{SortTop{}}(take{}(cellSetItem{}(C:SortXCell{})), \top{SortTop{}}()),
      \and{SortTop{}}(got{}(C:SortXCell{}), \top{SortTop{}}())
  ) [label{}("take")]
"#;

/// The matcher's answer for `pattern` against `subject`, both read in `definition`.
fn rewrite_match(definition: &BackendDefinition, pattern: &str, subject: &str) -> MatchResult {
    match_terms_in_definition(
        MatchMode::Rewrite,
        definition,
        &internal_term(definition, pattern),
        &internal_term(definition, subject),
    )
}

/// The one binding of a successful match, as `(variable name, term)`.
fn bindings(result: &MatchResult) -> Vec<(String, k_rust_backend::term::Term)> {
    let MatchResult::Success(substitution) = result else {
        panic!("expected a match: {result:?}");
    };
    substitution
        .iter()
        .map(|(variable, term)| (variable.name.to_string(), term.clone()))
        .collect()
}

/// cell-below-its-collection (kk:t260-cell-collection-subsort, decided one-cell-collection),
/// at a `Set` collection: `inj{XCell, XCellSet}(x())` is the collection of the one instance
/// `x()`, built so at its construction (`BackendDefinition::canonical_injection`), so it is the
/// term `XCellSetItem(x())`; under the injection into `KItem` the written chain
/// `XCell < XCellSet < KItem` makes `inj{XCell, KItem}(x())` that collection's injection. The
/// pattern `XCellSetItem(C)` matches either at `C = x()`, directly and under `KItem`, where apart
/// refuted both (`DifferentSymbols`, `DifferentSorts`). Nothing is recorded: the reading is built
/// into the term. Contrast: the collection of two instances `{x(), y()}` is no cell's injection
/// (the terms differ), and the one-instance pattern binds nothing against it: the matcher leaves
/// the two collections to the collection solver, and the step of the next test refutes it.
#[test]
fn a_cell_injected_into_its_set_collection_is_the_one_instance_set() {
    let definition = load(SET_CELLS);
    assert_eq!(
        internal_term(&definition, "inj{SortXCell{}, SortXCellSet{}}(x{}())"),
        internal_term(&definition, "cellSetItem{}(x{}())"),
    );
    assert_eq!(
        internal_term(&definition, "inj{SortXCell{}, SortKItem{}}(x{}())"),
        internal_term(
            &definition,
            "inj{SortXCellSet{}, SortKItem{}}(cellSetItem{}(x{}()))"
        ),
    );
    let x = internal_term(&definition, "x{}()");
    let direct = rewrite_match(
        &definition,
        "cellSetItem{}(C:SortXCell{})",
        "inj{SortXCell{}, SortXCellSet{}}(x{}())",
    );
    assert_eq!(bindings(&direct), vec![("C".to_owned(), x.clone())]);
    let under_kitem = rewrite_match(
        &definition,
        "inj{SortXCellSet{}, SortKItem{}}(cellSetItem{}(C:SortXCell{}))",
        "inj{SortXCell{}, SortKItem{}}(x{}())",
    );
    assert_eq!(bindings(&under_kitem), vec![("C".to_owned(), x.clone())]);
    // A variable at the collection's sort under KItem takes the one-instance collection.
    let at_collection = rewrite_match(
        &definition,
        "inj{SortXCellSet{}, SortKItem{}}(S:SortXCellSet{})",
        "inj{SortXCell{}, SortKItem{}}(x{}())",
    );
    assert_eq!(
        bindings(&at_collection),
        vec![(
            "S".to_owned(),
            internal_term(&definition, "cellSetItem{}(x{}())")
        )]
    );
    // Contrast: two instances. The pattern, written either way, is the collection `{C}`; the
    // matcher leaves the pair of collections to the collection solver (no binding), which the
    // step's refutation in the next test completes.
    for pattern in [
        "cellSetItem{}(C:SortXCell{})",
        "inj{SortXCell{}, SortXCellSet{}}(C:SortXCell{})",
    ] {
        let two = rewrite_match(
            &definition,
            pattern,
            "cellSetConcat{}(cellSetItem{}(x{}()), cellSetItem{}(y{}()))",
        );
        assert!(
            matches!(
                &two,
                MatchResult::Indeterminate { substitution, remainder }
                    if substitution.is_empty() && remainder.len() == 1
            ),
            "{pattern}: {two:?}"
        );
    }
    assert_ne!(
        internal_term(&definition, "inj{SortXCell{}, SortXCellSet{}}(x{}())"),
        internal_term(
            &definition,
            "cellSetConcat{}(cellSetItem{}(x{}()), cellSetItem{}(y{}()))"
        ),
    );
}

/// The same row at a `Set` collection, by unification and by a rewrite's result: the unifier
/// binds a variable at the collection's sort to the one-instance collection; the rule `put`,
/// whose right side writes `inj{XCell, XCellSet}(C)`, gives from `put(x())` the successor
/// `done(XCellSetItem(x()))`; the rule `take`, whose left side reads `XCellSetItem(C)`, steps
/// from `take(inj{XCell, XCellSet}(x()))` to `got(x())`. Each in both reading modes, recording
/// nothing. Contrast: `take` of the collection of two instances is stuck, its left side refuted
/// because `{C}` holds one element, the subject two, and the pattern has no rest to take the
/// second.
#[test]
fn a_cell_injected_into_its_set_collection_unifies_and_rewrites_as_the_one_instance_set() {
    let definition = load(SET_CELLS);
    let unified = unify_term_pairs(
        &definition,
        Substitution::new(),
        [(
            internal_term(
                &definition,
                "inj{SortXCellSet{}, SortKItem{}}(S:SortXCellSet{})",
            ),
            internal_term(&definition, "inj{SortXCell{}, SortKItem{}}(x{}())"),
        )],
    );
    let UnificationResult::Unified(unification) = unified else {
        panic!("expected a unifier: {unified:?}");
    };
    assert_eq!(
        unification
            .substitution
            .iter()
            .map(|(variable, term)| (variable.name.to_string(), term.clone()))
            .collect::<Vec<_>>(),
        vec![(
            "S".to_owned(),
            internal_term(&definition, "cellSetItem{}(x{}())")
        )]
    );
    let done = internal_term(&definition, "done{}(cellSetItem{}(x{}()))");
    let got = internal_term(&definition, "got{}(x{}())");
    let two = "take{}(cellSetConcat{}(cellSetItem{}(x{}()), cellSetItem{}(y{}())))";
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            leaves(&definition, "put{}(x{}())", mode),
            vec![(true, done.clone(), 0)],
            "{mode:?}"
        );
        assert_eq!(
            leaves(
                &definition,
                "take{}(inj{SortXCell{}, SortXCellSet{}}(x{}()))",
                mode
            ),
            vec![(true, got.clone(), 0)],
            "{mode:?}"
        );
        assert_eq!(
            leaves(&definition, two, mode),
            vec![(true, internal_term(&definition, two), 0)],
            "{mode:?}"
        );
    }
}

/// A `Map` cell collection `<accts>` of `<acct>` instances keyed by their first subcell, of
/// sort `IdCell`, with a rule `keyof` that reads a one-instance collection's key.
const MAP_CELLS: &str = r#"
  sort SortKItem{} []
  sort SortIdCell{} []
  sort SortBalCell{} []
  sort SortAcctCell{} []
  sort SortAcctsCell{} []
  sort SortTop{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol ida{}() : SortIdCell{} [constructor{}(), functional{}()]
  symbol idb{}() : SortIdCell{} [constructor{}(), functional{}()]
  symbol bal{}() : SortBalCell{} [constructor{}(), functional{}()]
  symbol acct{}(SortIdCell{}, SortBalCell{}) : SortAcctCell{}
    [constructor{}(), functional{}(), injective{}(), cell{}()]
  symbol accts{}(SortAcctCellMap{}) : SortAcctsCell{}
    [constructor{}(), functional{}(), injective{}(), cell{}()]
  hooked-sort SortAcctCellMap{}
    [hook{}("MAP.Map"), unit{}(acctMapUnit{}()), element{}(acctMapItem{}()),
     concat{}(acctMapConcat{}())]
  hooked-symbol acctMapUnit{}() : SortAcctCellMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol acctMapItem{}(SortIdCell{}, SortAcctCell{}) : SortAcctCellMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol acctMapConcat{}(SortAcctCellMap{}, SortAcctCellMap{}) : SortAcctCellMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  symbol keyof{}(SortAcctCellMap{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  symbol key{}(SortIdCell{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(Value:SortAcctCellMap{},
      \equals{SortAcctCellMap{}, R}(Value:SortAcctCellMap{}, inj{SortAcctCell{}, SortAcctCellMap{}}(From:SortAcctCell{})))
      [subsort{SortAcctCell{}, SortAcctCellMap{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortAcctCell{}, SortKItem{}}(From:SortAcctCell{})))
      [subsort{SortAcctCell{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortAcctCellMap{}, SortKItem{}}(From:SortAcctCellMap{})))
      [subsort{SortAcctCellMap{}, SortKItem{}}()]
  axiom{} \rewrites{SortTop{}}(
      \and{SortTop{}}(keyof{}(acctMapItem{}(K:SortIdCell{}, A:SortAcctCell{})), \top{SortTop{}}()),
      \and{SortTop{}}(key{}(K:SortIdCell{}), \top{SortTop{}}())
  ) [label{}("keyof")]
"#;

/// cell-below-its-collection at a `Map` collection: `inj{AcctCell, AcctCellMap}(acct(ida(), bal()))`
/// is the binding of the instance's key, `ida()` by the key equation `acctKey(acct(Key, _)) =
/// Key`, to the instance, so it is the term `acctMapItem(ida(), acct(ida(), bal()))`, and under
/// `KItem` the injection of that map. The pattern `acctMapItem(K, A)` matches it at `K = ida()`;
/// unification binds a variable at the map's sort under `KItem` to that binding; the rule `keyof`
/// steps from it to `key(ida())`, in both modes, recording nothing. Contrast: the binding of
/// another key, `idb() |-> acct(ida(), bal())`, is not the instance's injection (its key is not
/// what the key equation states of the instance), and `keyof` of the map of two instances is
/// stuck, its left side refuted because the one-binding pattern has no rest to take the second
/// binding. An instance whose key the equation does not compute here (a variable `A:AcctCell`)
/// keeps its injection: its one-instance map is not built.
/// A function `name` at `(AcctCell) : IdCell` whose one equation is the key equation of the
/// collection, in the compiled form of t39 kore.txt:325-341: `name(X0)` is `Key` where
/// `X0 ∈ acct(Key, Rest)`.
fn key_equation(name: &str) -> String {
    format!(
        r#"
  symbol {name}{{}}(SortAcctCell{{}}) : SortIdCell{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(
          \in{{SortAcctCell{{}}, R}}(X0:SortAcctCell{{}}, acct{{}}(Key:SortIdCell{{}}, Rest:SortBalCell{{}})),
          \top{{R}}())),
      \equals{{SortIdCell{{}}, R}}({name}{{}}(X0:SortAcctCell{{}}),
          \and{{SortIdCell{{}}}}(Key:SortIdCell{{}}, \top{{SortIdCell{{}}}}())))
  [label{{}}("{name}")]
"#
    )
}

/// [`MAP_CELLS`] with its one key equation, `acctKey(acct(Key, _)) = Key`.
fn map_cells() -> BackendDefinition {
    load(&format!("{MAP_CELLS}{}", key_equation("acctKey")))
}

/// The Map cell collection's sort.
fn acct_map() -> k_rust_backend::term::Sort {
    k_rust_backend::term::Sort::simple("SortAcctCellMap")
}

/// cell-below-its-collection at a `Map` collection reads the instance's key from the
/// definition's key equation, found by its shape: with the one equation `acctKey(acct(Key, _)) =
/// Key` the instance `acct(ida(), bal())` injected into the map's sort is `ida() |-> acct(ida(),
/// bal())`, the key at the position the equation projects (0). With two functions of that shape
/// (`acctKey` and `otherKey`) the text states no one key: the load names both, and the injection
/// is kept. With none (the bare [`MAP_CELLS`]) there is nothing to read the key from: the load
/// names no equation, and the injection is kept.
#[test]
fn a_map_cell_collections_key_is_read_from_its_one_key_equation() {
    let instance = "acct{}(ida{}(), bal{}())";
    let injected = format!("inj{{SortAcctCell{{}}, SortAcctCellMap{{}}}}({instance})");
    let one = map_cells();
    assert_eq!(
        one.cell_collection_key_equations(&acct_map()),
        Some(vec![("acctKey", "acct", 0)])
    );
    assert_eq!(
        internal_term(&one, &injected),
        internal_term(&one, &format!("acctMapItem{{}}(ida{{}}(), {instance})"))
    );
    let kept = |definition: &BackendDefinition| {
        matches!(
            internal_term(definition, &injected).kind(),
            k_rust_backend::term::TermKind::Injection { .. }
        )
    };
    assert!(!kept(&one));
    let two = load(&format!(
        "{MAP_CELLS}{}{}",
        key_equation("acctKey"),
        key_equation("otherKey")
    ));
    assert_eq!(
        two.cell_collection_key_equations(&acct_map()),
        Some(vec![("acctKey", "acct", 0), ("otherKey", "acct", 0)])
    );
    assert!(kept(&two), "two key equations: no one key, the injection is kept");
    let none = load(MAP_CELLS);
    assert_eq!(
        none.cell_collection_key_equations(&acct_map()),
        Some(Vec::new())
    );
    assert!(kept(&none), "no key equation: the injection is kept");
}

/// A kept injection at the collection's own sort, `inj{AcctCell, AcctCellMap}(A)` (its key not
/// computed: `A` is a variable), against a collection is not refuted by the roots in rewrite
/// matching, where an injection's root and a collection's would otherwise clash: against the
/// one-instance map of `acct(ida(), bal())` it matches at `A = acct(ida(), bal())`, and against a
/// map of two instances, of which it may be neither, it is left open. Contrast: the canonical
/// one-instance map of `acct(ida(), bal())` is refuted by the one-binding pattern at another key,
/// `idb() |-> A`.
#[test]
fn a_kept_cell_injection_against_its_collection_is_not_refuted_in_rewrite_matching() {
    let definition = map_cells();
    let instance = "acct{}(ida{}(), bal{}())";
    let binding = format!("acctMapItem{{}}(ida{{}}(), {instance})");
    let kept = "inj{SortAcctCell{}, SortAcctCellMap{}}(A:SortAcctCell{})";
    assert_eq!(
        bindings(&rewrite_match(&definition, kept, &binding)),
        vec![("A".to_owned(), internal_term(&definition, instance))]
    );
    let two = format!(
        "acctMapConcat{{}}({binding}, acctMapItem{{}}(idb{{}}(), acct{{}}(idb{{}}(), bal{{}}())))"
    );
    let open = rewrite_match(&definition, kept, &two);
    assert!(
        !matches!(open, MatchResult::Failed(_)),
        "a kept injection against two instances is open: {open:?}"
    );
    let other_key = rewrite_match(
        &definition,
        "acctMapItem{}(idb{}(), A:SortAcctCell{})",
        &format!("inj{{SortAcctCell{{}}, SortAcctCellMap{{}}}}({instance})"),
    );
    assert!(
        matches!(other_key, MatchResult::Failed(_)),
        "{other_key:?}"
    );
}

#[test]
fn a_cell_injected_into_its_map_collection_is_the_binding_of_its_key() {
    let definition = map_cells();
    let instance = "acct{}(ida{}(), bal{}())";
    let injected = format!("inj{{SortAcctCell{{}}, SortAcctCellMap{{}}}}({instance})");
    let binding = format!("acctMapItem{{}}(ida{{}}(), {instance})");
    assert_eq!(
        internal_term(&definition, &injected),
        internal_term(&definition, &binding)
    );
    assert_eq!(
        internal_term(
            &definition,
            &format!("inj{{SortAcctCell{{}}, SortKItem{{}}}}({instance})")
        ),
        internal_term(
            &definition,
            &format!("inj{{SortAcctCellMap{{}}, SortKItem{{}}}}({binding})")
        ),
    );
    let matched = rewrite_match(
        &definition,
        "acctMapItem{}(K:SortIdCell{}, A:SortAcctCell{})",
        &injected,
    );
    assert_eq!(
        bindings(&matched),
        vec![
            ("A".to_owned(), internal_term(&definition, instance)),
            ("K".to_owned(), internal_term(&definition, "ida{}()")),
        ]
    );
    let unified = unify_term_pairs(
        &definition,
        Substitution::new(),
        [(
            internal_term(
                &definition,
                "inj{SortAcctCellMap{}, SortKItem{}}(M:SortAcctCellMap{})",
            ),
            internal_term(
                &definition,
                &format!("inj{{SortAcctCell{{}}, SortKItem{{}}}}({instance})"),
            ),
        )],
    );
    let UnificationResult::Unified(unification) = unified else {
        panic!("expected a unifier: {unified:?}");
    };
    assert_eq!(
        unification
            .substitution
            .iter()
            .map(|(variable, term)| (variable.name.to_string(), term.clone()))
            .collect::<Vec<_>>(),
        vec![("M".to_owned(), internal_term(&definition, &binding))]
    );
    let key = internal_term(&definition, "key{}(ida{}())");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            leaves(&definition, &format!("keyof{{}}({injected})"), mode),
            vec![(true, key.clone(), 0)],
            "{mode:?}"
        );
    }
    // Contrast: another key, two instances, an instance no constructor shows.
    assert_ne!(
        internal_term(&definition, &injected),
        internal_term(
            &definition,
            &format!("acctMapItem{{}}(idb{{}}(), {instance})")
        )
    );
    let two = format!(
        "keyof{{}}(acctMapConcat{{}}({binding}, acctMapItem{{}}(idb{{}}(), acct{{}}(idb{{}}(), bal{{}}()))))"
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            leaves(&definition, &two, mode),
            vec![(true, internal_term(&definition, &two), 0)],
            "{mode:?}"
        );
    }
    // A pattern instance whose key no constructor shows still matches a concrete cell under
    // `KItem`, at the instance of which the subject is the one-instance map.
    let under_kitem = rewrite_match(
        &definition,
        "inj{SortAcctCell{}, SortKItem{}}(A:SortAcctCell{})",
        &format!("inj{{SortAcctCell{{}}, SortKItem{{}}}}({instance})"),
    );
    assert_eq!(
        bindings(&under_kitem),
        vec![("A".to_owned(), internal_term(&definition, instance))]
    );
    let opaque = internal_term(
        &definition,
        "inj{SortAcctCell{}, SortAcctCellMap{}}(A:SortAcctCell{})",
    );
    assert!(
        matches!(
            opaque.kind(),
            k_rust_backend::term::TermKind::Injection { .. }
        ),
        "{opaque:?}"
    );
}

/// A `List` cell collection `<items>` of `<item>` instances (`a()` and `b()`), with the subsort
/// sentences `ItemCell < ItemCellList`, `ItemCell < KItem` and `ItemCellList < KItem`, and rules
/// that write a cell where its collection stands (`put`) and read a one-instance list (`take`).
const LIST_CELLS: &str = r#"
  sort SortKItem{} []
  sort SortItemCell{} []
  sort SortItemsCell{} []
  sort SortTop{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol a{}() : SortItemCell{} [constructor{}(), functional{}(), cell{}()]
  symbol b{}() : SortItemCell{} [constructor{}(), functional{}(), cell{}()]
  symbol items{}(SortItemCellList{}) : SortItemsCell{} [constructor{}(), functional{}(), cell{}()]
  hooked-sort SortItemCellList{}
    [hook{}("LIST.List"), unit{}(itemListUnit{}()), element{}(itemListItem{}()),
     concat{}(itemListConcat{}())]
  hooked-symbol itemListUnit{}() : SortItemCellList{} [function{}(), total{}(), hook{}("LIST.unit")]
  hooked-symbol itemListItem{}(SortItemCell{}) : SortItemCellList{}
    [function{}(), total{}(), hook{}("LIST.element")]
  hooked-symbol itemListConcat{}(SortItemCellList{}, SortItemCellList{}) : SortItemCellList{}
    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
  symbol put{}(SortItemCell{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  symbol take{}(SortItemCellList{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  symbol done{}(SortItemCellList{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  symbol got{}(SortItemCell{}) : SortTop{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(Value:SortItemCellList{},
      \equals{SortItemCellList{}, R}(Value:SortItemCellList{}, inj{SortItemCell{}, SortItemCellList{}}(From:SortItemCell{})))
      [subsort{SortItemCell{}, SortItemCellList{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortItemCell{}, SortKItem{}}(From:SortItemCell{})))
      [subsort{SortItemCell{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortItemCellList{}, SortKItem{}}(From:SortItemCellList{})))
      [subsort{SortItemCellList{}, SortKItem{}}()]
  axiom{} \rewrites{SortTop{}}(
      \and{SortTop{}}(put{}(C:SortItemCell{}), \top{SortTop{}}()),
      \and{SortTop{}}(done{}(inj{SortItemCell{}, SortItemCellList{}}(C:SortItemCell{})), \top{SortTop{}}())
  ) [label{}("put")]
  axiom{} \rewrites{SortTop{}}(
      \and{SortTop{}}(take{}(itemListItem{}(C:SortItemCell{})), \top{SortTop{}}()),
      \and{SortTop{}}(got{}(C:SortItemCell{}), \top{SortTop{}}())
  ) [label{}("take")]
"#;

/// cell-below-its-collection at a `List` collection (a list of cells read by the cell-collection
/// reader's parts, `query::cell_collection_parts`): `inj{ItemCell, ItemCellList}(a())` is the
/// list of the one instance, the term `itemListItem(a())`, and along the written chain
/// `ItemCell < ItemCellList < KItem` `inj{ItemCell, KItem}(a())` is that list's injection. The
/// pattern `itemListItem(C)` matches it at `C = a()`; unification binds a variable at the list's
/// sort under `KItem` to that list; `put(a())` steps to `done(itemListItem(a()))` and
/// `take(inj{ItemCell, ItemCellList}(a()))` to `got(a())`, in both modes, recording nothing.
/// Contrast: the list of two instances `a(), b()` is not the injection of `a()`, and `take` of it
/// is stuck, the one-element pattern refuted.
#[test]
fn a_cell_injected_into_its_list_collection_is_the_one_instance_list() {
    let definition = load(LIST_CELLS);
    let injected = "inj{SortItemCell{}, SortItemCellList{}}(a{}())";
    let one = "itemListItem{}(a{}())";
    assert_eq!(
        internal_term(&definition, injected),
        internal_term(&definition, one)
    );
    assert_eq!(
        internal_term(&definition, "inj{SortItemCell{}, SortKItem{}}(a{}())"),
        internal_term(
            &definition,
            &format!("inj{{SortItemCellList{{}}, SortKItem{{}}}}({one})")
        ),
    );
    let matched = rewrite_match(&definition, "itemListItem{}(C:SortItemCell{})", injected);
    assert_eq!(
        bindings(&matched),
        vec![("C".to_owned(), internal_term(&definition, "a{}()"))]
    );
    let unified = unify_term_pairs(
        &definition,
        Substitution::new(),
        [(
            internal_term(
                &definition,
                "inj{SortItemCellList{}, SortKItem{}}(L:SortItemCellList{})",
            ),
            internal_term(&definition, "inj{SortItemCell{}, SortKItem{}}(a{}())"),
        )],
    );
    let UnificationResult::Unified(unification) = unified else {
        panic!("expected a unifier: {unified:?}");
    };
    assert_eq!(
        unification
            .substitution
            .iter()
            .map(|(variable, term)| (variable.name.to_string(), term.clone()))
            .collect::<Vec<_>>(),
        vec![("L".to_owned(), internal_term(&definition, one))]
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            leaves(&definition, "put{}(a{}())", mode),
            vec![(
                true,
                internal_term(&definition, &format!("done{{}}({one})")),
                0
            )],
            "{mode:?}"
        );
        assert_eq!(
            leaves(&definition, &format!("take{{}}({injected})"), mode),
            vec![(true, internal_term(&definition, "got{}(a{}())"), 0)],
            "{mode:?}"
        );
    }
    // Contrast: two instances.
    let two = "itemListConcat{}(itemListItem{}(a{}()), itemListItem{}(b{}()))";
    assert_ne!(
        internal_term(&definition, injected),
        internal_term(&definition, two)
    );
    let stuck = format!("take{{}}({two})");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            leaves(&definition, &stuck, mode),
            vec![(true, internal_term(&definition, &stuck), 0)],
            "{mode:?}"
        );
    }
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
