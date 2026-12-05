//! What krust answers at registry rows whose reading it once took silently, each shown on a
//! small text. When krust's behaviour at a row is changed to record its reading, the test of that
//! row changes with it and shows the recorded behaviour (`rewrite-free-set-variable`,
//! `overload-uncovered-arguments`, `cell-below-its-collection`, `binder-middle-variable-position`,
//! `substitution-variable-position`, `bytes-pad-added-length`, `start-counter`,
//! `hook-constant-recognition`, `constructor-terms-finite`, and `requires-of-several-values-or`
//! and `requires-predicate-at-bool` at a term equation's `requires`, a predicate
//! simplification's, and a claim's `requires` and `ensures`, below; `constructor-term-value-count`
//! at the collection hooks that decide by term identity; `binder-middle-capture` is no row since
//! KCore's rel51 settled its point, and its test shows krust computing the text's value there
//! with no reading of that point). `start-counter` is recorded where a run starts from a
//! kompiled definition's admitted start (krun's route), and where an execute or search request
//! passes the readings of the start it runs (`startReadings`, which the napi binding's
//! `kompiledStart` gives), and in `krust fuzz`'s cases of a source program, which run their
//! start's admission with its readings; the routes that still run the assembled initializer
//! application (kink, krs-exec) pass no start readings (docs/compatibility.md, pending).
//!
//! `hookless-token-beyond-regex` (element) is recorded at each rewrite step and each equation
//! application by an axiom that lists it (`kRustAxiomReadings`, which the frontend writes on an
//! axiom holding `#token(t, S)` at a hookless sort whose token productions read no `t`;
//! `RuleAttributes::frontend_readings`), where the axiom applies; a strict run stops there
//! (below). Its other uses answer it too: an `smt-lemma` statement and a conditional ceil lemma
//! are stated only in a scope that takes it (`smt::z3`'s and `definedness`'s tests), the
//! definedness fold, the deferred atom's function step and ceil decision and a predicate
//! simplification ask it where the instance applies (below), the critical-pair check pairs such
//! an equation with nothing (below), the hook-law sampling skips its instances where the
//! `requires` holds (`Skipped::requires_reading`, `hook_laws`'s tests), the coverage makes no
//! untried entry of its guard (`tests::guards`), an `owise` equation beside a competitor holding
//! the token lists it, and so does a claim from K source (`module_to_kore`'s tests); a claim
//! listing it is refused, naming the row (below; ticket krust-hookless-dv-reading-claims for a
//! claim channel). krun's admitted start unfolds no equation listing it: a nullary function the
//! initializer calls stays applied for the run's first simplification, which asks it (`cli`'s
//! tests), and an initializer's own such equation refuses the constructor start
//! (`StartRefusal::InitializerReading`). A configuration holding such a token is refused at KORE
//! emission (`cli`'s tests).
//!
//! `requires-of-several-values-or` and `requires-predicate-at-bool` (can-evaluate-to-true) are
//! recorded wherever a decision rests on them: a rewrite rule's, a term equation's and a predicate
//! simplification's (`PredicateRewriteRule`) `requires` at the simplifier's attempts, a ceil
//! equation's at the definedness fold and its conditional ceil lemmas (`definedness`'s tests), a
//! claim's `requires` and `ensures` (`ReachabilityClaim::requires_reads` and `ensures_reads`,
//! below), and an `smt-lemma`'s statement in the solver's prelude, stated only in a default-mode
//! scope (`smt::lemma_assertions`). The critical-pair check and the hook-law sampling (which
//! skips such an instance by name, `Skipped::requires_reading`) take neither and conclude nothing
//! from them (`confluence`'s and `hook_laws`'s tests).
//!
//! The rows where krust still takes a reading without recording it, each with its ticket (a
//! strict run does not stop at any of them):
//! 1. `constructor-term-value-count`: one-value. The row stays only for the part still parked
//!    at the load's claims, where it is built in and a run uses the claims as given
//!    (docs/compatibility.md, parked by ruling a8 2026-11-28). The hook part is now recorded: a
//!    run's step and each collection hook that decides by term identity read it where their
//!    answer rests on a constructor's at most one value
//!    (`SymbolAttributes::constructor_one_value_read`, `Term::constructor_one_value_read`), the
//!    hooks once that answer is settled (the tests below); ticket
//!    krust-ctor-value-count-load-reading.
//! 2. (none: `float-zero-literal-sign` is now recorded where the collection solver's two
//!    bindings of one variable, `SET.difference` and the SMT translation of a constructor-like
//!    term's domain rest on two zero tokens of different written sign being two values: the
//!    solver and the hook read it as `head::ReadingPair::separates` does, a strict run stopping
//!    there; the SMT translation states `true` only in a default-mode scope, which records it,
//!    and elsewhere reads the domain as any term's, which holds in every reading
//!    (`set_difference_of_the_two_zeros_reads_written_sign` below, and the unit tests
//!    `two_bindings_of_one_variable_at_the_two_zeros_read_written_sign` and
//!    `a_domain_resting_on_two_zero_keys_reads_written_sign_symbolically`); ticket
//!    krust-float-zero-literal-sign.)
//! 3. `hookless-token-beyond-regex`: element, in a KORE text that holds such a token and carries
//!    no `kRustAxiomReadings` list (one kompiled by another frontend, or written by hand), whose
//!    axioms the backend reads as resting on nothing. A use of a listing axiom asks it, states it
//!    only where taken, or concludes nothing from it (above); not yet a silent row but still
//!    open: a configuration holding the token is refused at emission rather than asked (the
//!    admitted start's fallback to the initializer application would now ask it, untried there),
//!    `StartRefusal::InitializerReading` is reached only from hand-written KORE and has no test,
//!    `rewrite::step`'s untried-entry filter has no listing-rule test of its own (its equation
//!    twin in `simplify::scan` has), and a claim listing it is refused, not proven (its reading
//!    belongs in the claim's `kRustClaimReadings`); tickets krust-hookless-dv-reading and
//!    krust-hookless-dv-reading-claims.
//! 4. (`claim-without-path-attribute` is recorded: the frontend lists claim-all-path on the
//!    claim's KORE, `kRustClaimReadings`, and the claim's proof takes it before its first step,
//!    `ReachabilityClaim::frontend_readings`; k-rust's
//!    `kprove_records_the_modality_of_a_claim_with_no_path_attribute`.)
//! 5. (`claim-unmentioned-counter` is recorded: the frontend lists counter-any on the KORE of a
//!    claim that does not mention the generated counter, beside claim-all-path in the same
//!    `kRustClaimReadings`, and the claim's proof takes it before its first step; k-rust's
//!    `kprove_records_the_counter_reading_of_a_claim_not_mentioning_the_counter`.)
//! 6. (`array-value-identity` is recorded: at kk:t764-array-sort's pair, `arr(.List, 2, 0)` and
//!    `arr(ListItem(0), 2, 0)` (`makeArray(2, 0)` and its write of 0 at 0), the term layer
//!    separates nothing (`==K`, the apartness search under matching and unification, the
//!    rule index's clash walk), and where an answer rests on it a default-mode run takes the
//!    decided `rest` and records it, a strict run stopping there
//!    (`keq_at_the_array_pair_reads_array_value_identity` below). Only the pair is read, by
//!    a8's ruling T764VAL; the wider class of arrays of one length, default and values below
//!    the length is not.)
//! 7. `start-counter` at the start routes that pass no start readings (above: kink, krs-exec;
//!    each can pass its start's readings as an execute or search request's `startReadings`), and
//!    at a pattern search (`searchPattern`, `searchPatternPaths`), whose request takes no
//!    `startReadings`; ticket krust-start-counter-reading.
//! 8. (`literal-two-token-productions`, `literal-keyword-and-token-production`,
//!    `literal-equal-prec-regex` and `literal-own-prec-in-rule-view`, per-production,
//!    per-production-token and literal-first in the frontend's kompile-time rule, context, claim
//!    and configuration parses, are recorded: the parse keeps the readings it took on the
//!    sentence (k-rust's `inner::parse_readings`; a context's heating and cooling rules and a
//!    configuration's initializer rules carry them, and a sentence a macro or alias rule expands
//!    adds those of every macro rule whose right side its expansion copied in, `expand_macros`),
//!    and the KORE lists them, a rule's or an
//!    equation's in its `kRustAxiomReadings`, a claim's in its `kRustClaimReadings`, the
//!    initializers' in theirs, which krun's admitted start takes as its start's readings. By a8's
//!    ruling (A) a frontend row is a reading those lists may carry
//!    (`open_point::FRONTEND_PARAMETERS`) and nothing else: a run asks, records, stops at and
//!    grants it as any listed reading, and no step resolves or branches on it
//!    (`open_points`' `the_frontend_rows_are_listed_readings_no_step_resolves` and
//!    `a_frontend_rows_listed_reading_is_asked_recorded_and_granted_and_decides_nothing`;
//!    k-rust's `module_to_kore` and `cli` tests). `literal-own-prec-below-regex` is the program
//!    view's row, recorded on a program parse's answer. A program, configuration value or
//!    search pattern a macro expands takes the macro rule's readings at krun's start (k-rust's
//!    `KompiledStart::content_readings`, `BackendMatchTarget::readings`), and is refused where
//!    no list carries them (`kast --output kore`). Left open: a macro rule that did not fire,
//!    and might under another reading, adds nothing; ticket krust-literal-rows-rule-view.)
//! 9. The same rows, literal-first: in a program parse beside the lexemes a private import
//!    brings (`ID-SYNTAX`'s or `KVAR-SYNTAX`'s, whose view is not ruled), and in the parse of a
//!    context alias, which no lexing walk judges. Both read the literal (`kw(abc)` is a `Kw`) and
//!    record no reading; ticket krust-literal-rows-alias-view.
//!
//! KCore's rel51 dropped `string-code-point-above-255`, `string-replace-large-count` and
//! `string-replace-overlapping-occurrences` from this list: their entries are settled at the
//! values krust gives silently (code points at every site, the term layer included; the
//! equations' replacement through the last match at a count of 2^64 or more; disjoint matches),
//! so those sites read no row.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::matching::{FailReason, MatchMode, MatchResult, match_terms_in_definition};
use k_rust_backend::open_point::{
    NamedReadings, OpenPoint, OpenPoints, ParameterReading, ReadingMode, ReadingScope,
};
use k_rust_backend::rewrite::{
    ExecutionBranchMode, ExecutionLeaf, ExecutionOptions, HaltReason, IndeterminateReason, Pattern,
};
use k_rust_backend::search::{IncompleteSearch, SearchOptions, SearchType, search_graph};
use k_rust_backend::substitution::Substitution;
use k_rust_backend::term::HeadRole;
use k_rust_backend::unification::{UnificationResult, unify_term_pairs};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{
    FUNCTIONAL_AXIOM, internal_term, with_constructor_axioms,
    with_constructor_axioms_outside_families,
};

/// The module `MAIN` of `sentences`, with kompile's no-confusion and injectivity sentences for
/// its constructors (`support::with_constructor_axioms`). The texts here stand for definitions a
/// frontend wrote (rules, subsort, overload and cell sentences in its shape), and no test here
/// asserts or names kk:t396-ctor-attribute-alone, so two constructor roots are apart, and a
/// constructor is decomposed, by a written sentence. A constructor against a non-constructor
/// head is apart by no written sentence, and still reads kk:t396 where a test meets one.
fn load(sentences: &str) -> BackendDefinition {
    let source = format!("[]\nmodule MAIN\n{sentences}\nendmodule []\n");
    let syntax = with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

/// [`load`] with no no-confusion sentence for two members of one overload family
/// (`support::with_constructor_axioms_outside_families`): the members' injectivity sentences
/// and every other pair's no-confusion are written, and the separation of two members is left
/// to kk:t407-overload-uncovered, which the texts loaded this way test.
fn load_members_unstated(sentences: &str) -> BackendDefinition {
    let source = format!("[]\nmodule MAIN\n{sentences}\nendmodule []\n");
    let syntax = with_constructor_axioms_outside_families(
        parse_definition(&source).expect("the definition parses"),
    );
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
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
    k_rust_backend::rewrite::execute_with_solver(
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

/// Each leaf of the run of `definition` from `initial` in reading mode `mode`: its halt, its
/// term, and how many diagnostics (parameter readings and marks included) its path carries.
fn leaves(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
) -> Vec<(bool, k_rust_backend::term::Term, usize)> {
    run(definition, initial, mode)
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

/// Whether a run from `initial` in `mode` steps to the one end `end`, a term at functional{}()
/// constructors no one-value sentence speaks of, whose count the end asks (kk:t400 and kk:t397,
/// ruling a8, 2026-12-02): a default run records only the count's pair, `one-value` and
/// `functional-axiom`, and stops there `Stuck`; a strict run reaches the same term and halts
/// there at the pair's points jointly, kk:t397's `functional-attribute-meaning` and t400's
/// `constructor-term-value-count`, either of which a named reading answers (no sentence states
/// the count; ruling STOPSET: a stop names its whole set), taking no reading. So a step that
/// reads no row of its own is told by the end's readings being the count's alone.
fn steps_to_an_end_asking_only_the_count(
    definition: &BackendDefinition,
    initial: &str,
    end: &k_rust_backend::term::Term,
    mode: ReadingMode,
) -> bool {
    let leaves = run(definition, initial, mode);
    match mode {
        ReadingMode::Strict => matches!(
            leaves.as_slice(),
            [leaf] if leaf.pattern.term == *end
                && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                    if names_point(reason, COUNT_PAIR_POINTS))
                && leaf.readings().is_empty()
        ),
        _ => matches!(
            leaves.as_slice(),
            [leaf] if leaf.pattern.term == *end
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == [ONE_VALUE, FUNCTIONAL_AXIOM]
                && leaf.diagnostics.len() == 2
        ),
    }
}

/// Whether `reason` is the point of the registry row rewrite-free-set-variable.
fn names_set_variable_row(reason: &IndeterminateReason) -> bool {
    matches!(
        reason,
        IndeterminateReason::OpenPoint { points, .. }
            if *points ==OpenPoint::REWRITE_FREE_SET_VARIABLE
            && points.to_string() =="rewrite-free-set-variable"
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
/// is the one successor, with nothing open and no reading of the row recorded (the leaf, an end
/// at the constructor `b`, also written `functional{}()`, records only the count's pair,
/// `one-value` and `functional-axiom`: kk:t400 and kk:t397 asked at an end, ruling a8,
/// 2026-12-02; re-recorded); and `a(@X)` is refuted at `b(c())`, where no valuation of `@X`
/// matches it.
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
                && leaf.readings() == [ONE_VALUE, FUNCTIONAL_AXIOM]
                && leaf.diagnostics.len() == 2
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
    let stopping = k_rust_backend::rewrite::execute_with_solver(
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
    // No reading of the row; the end `b(c())`, at a functional{}() constructor, records the
    // count's pair (kk:t400 and kk:t397 asked at an end, ruling a8; re-recorded).
    assert_eq!(exact.readings, [ONE_VALUE, FUNCTIONAL_AXIOM], "{exact:#?}");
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

/// KCore's overload family for kk:t407-overload-uncovered: `q(Exp, Exp)` overloading
/// `l(Int, Exp)` and `r(Exp, Int)`, with `Int < Exp`, and the rewrite axiom
/// `go(l(X:Int, E:Exp)) => done()` (under the free constructor `go`, since a run selects the
/// rules of a subject's fixed root by its symbol, and `r(..)` is no root `l(..)` is offered at).
/// `l` and `r` share the lower bound `(Int, Int)`. Without `meet`
/// the family has no production there and is not closed under meets (`l(i, inj(j))` and
/// `r(inj(i), j)` are both terminal at it and equated through `q`); with `meet` a production
/// `m(Int, Int)` overloaded by both `l` and `r` closes it, `l` and `r` then being equation heads
/// (`anywhere`) as `q` is; without it they are the family's least productions, constructors.
fn overload_family_text(meet: bool) -> BackendDefinition {
    overload_family_text_with(meet, "")
}

/// [`overload_family_text`] with the sentences `extra` added.
fn overload_family_text_with(meet: bool, extra: &str) -> BackendDefinition {
    overload_family_text_written(meet, true, extra)
}

/// [`overload_family_text_with`] whose overload axioms, without `written`, write each step only
/// at its instance where the lesser's `SortInt` argument is the constructor `zero()` (for `q`
/// over `l`, `q(inj(zero()), Y) = l(zero(), Y)`), so every step of the family is named at every
/// other argument by the attribute alone (kk:t197-overload-ctor), a step the text does not
/// write: the family's reading is asked wherever work crosses a step (k-rust-a8's rulings Q43c
/// and Q48 of 2026-12-04). With `written` each axiom is the step as kompile writes it.
fn overload_family_text_written(meet: bool, written: bool, extra: &str) -> BackendDefinition {
    load_members_unstated(&overload_family_sentences(meet, written, extra))
}

/// The sentences [`overload_family_text_written`] loads.
fn overload_family_sentences(meet: bool, written: bool, extra: &str) -> String {
    let (x, y) = if written {
        ("X:SortInt{}", "Y:SortInt{}")
    } else {
        ("zero{}()", "zero{}()")
    };
    let lesser = if meet {
        "anywhere{}(), functional{}(), injective{}()"
    } else {
        "constructor{}(), functional{}()"
    };
    let mut sentences = format!(
        r#"
  sort SortInt{{}} []
  sort SortExp{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}(), injective{{}}()]
  symbol one{{}}() : SortInt{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol done{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol go{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol q{{}}(SortExp{{}}, SortExp{{}}) : SortExp{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  symbol l{{}}(SortInt{{}}, SortExp{{}}) : SortExp{{}} [{lesser}]
  symbol r{{}}(SortExp{{}}, SortInt{{}}) : SortExp{{}} [{lesser}]
  axiom{{R}} \exists{{R}}(Val:SortExp{{}},
      \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, inj{{SortInt{{}}, SortExp{{}}}}(From:SortInt{{}})))
      [subsort{{SortInt{{}}, SortExp{{}}}}()]
  axiom{{R}} \equals{{SortExp{{}}, R}}(
      q{{}}(inj{{SortInt{{}}, SortExp{{}}}}({x}), Y:SortExp{{}}),
      l{{}}({x}, Y:SortExp{{}})
  ) [symbol-overload{{}}(q{{}}(), l{{}}())]
  axiom{{R}} \equals{{SortExp{{}}, R}}(
      q{{}}(X:SortExp{{}}, inj{{SortInt{{}}, SortExp{{}}}}({y})),
      r{{}}(X:SortExp{{}}, {y})
  ) [symbol-overload{{}}(q{{}}(), r{{}}())]
  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(go{{}}(l{{}}(X:SortInt{{}}, E:SortExp{{}})), \top{{SortExp{{}}}}()),
      \and{{SortExp{{}}}}(done{{}}(), \top{{SortExp{{}}}}())
  ) [label{{}}("lift")]
"#
    );
    if !written {
        sentences.push_str("  symbol zero{}() : SortInt{} [constructor{}(), functional{}()]\n");
    }
    if meet {
        sentences.push_str(&format!(
            r#"
  symbol m{{}}(SortInt{{}}, SortInt{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \equals{{SortExp{{}}, R}}(
      l{{}}(X:SortInt{{}}, inj{{SortInt{{}}, SortExp{{}}}}({y})),
      m{{}}(X:SortInt{{}}, {y})
  ) [symbol-overload{{}}(l{{}}(), m{{}}())]
  axiom{{R}} \equals{{SortExp{{}}, R}}(
      r{{}}(inj{{SortInt{{}}, SortExp{{}}}}({x}), Y:SortInt{{}}),
      m{{}}({x}, Y:SortInt{{}})
  ) [symbol-overload{{}}(r{{}}(), m{{}}())]
"#
        ));
    }
    sentences.push_str(extra);
    sentences
}

/// The reading `overload-uncovered-arguments#overload-equal`.
const OVERLOAD_EQUAL: ParameterReading = ParameterReading {
    parameter: "overload-uncovered-arguments",
    reading: "overload-equal",
};

/// Whether `reason` is the point of the registry row overload-uncovered-arguments.
fn names_overload_row(reason: &IndeterminateReason) -> bool {
    matches!(
        reason,
        IndeterminateReason::OpenPoint { points, .. }
            if *points ==OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS
            && points.to_string() =="overload-uncovered-arguments"
    )
}

/// Whether `leaves` is the one leaf `term`, an `Indeterminate` halt naming
/// overload-uncovered-arguments, with no reading recorded, as a strict run's leaf is
/// ([`open_at_overload_row_reading`] for a default run's).
fn open_at_overload_row(leaves: &[ExecutionLeaf], term: &k_rust_backend::term::Term) -> bool {
    open_at_overload_row_reading(leaves, term, &[])
}

/// [`open_at_overload_row`] with `readings` recorded, as a default run's leaf over a definition
/// of the overload family is: its constructors overload constructors, so its load records
/// overload-covered-arguments#overload-equal ([`COVERED_OVERLOAD_EQUAL`]), which every default
/// run over it lists, open leaves included, beside what its own steps took.
fn open_at_overload_row_reading(
    leaves: &[ExecutionLeaf],
    term: &k_rust_backend::term::Term,
    readings: &[ParameterReading],
) -> bool {
    matches!(
        leaves,
        [leaf] if leaf.pattern.term == *term
            && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason) if names_overload_row(reason))
            && leaf.readings() == readings
    )
}

/// Whether `leaves` is the one leaf `term`, a strict run stopped at its start by the loop head's
/// simplification, open(`parameter`), with no reading taken: the start's normalization asks
/// `parameter` before any rule is tried, and its stop is polled there, so the run states no end
/// that rests on it.
fn stopped_at_start(
    leaves: &[ExecutionLeaf],
    term: &k_rust_backend::term::Term,
    parameter: &str,
) -> bool {
    matches!(
        leaves,
        [leaf] if leaf.pattern.term == *term
            && matches!(&leaf.halt_reason, HaltReason::Simplification(
                k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. })
                if points.to_string() == parameter)
            && leaf.readings().is_empty()
    )
}

/// overload-uncovered-arguments (kk:t407-overload-uncovered, policy meet-closed-family): the
/// rule `go(l(X, E)) => done()` at `go(r(c(), one()))` (each subject below written without
/// its `go`). Both lift to `q`, where `inj(X)` against `c()`
/// fails, so `l(X, E)` is not `r(c(), one())` only if `l` and `r` are distinct at the
/// arguments `(c(), one())`, which no more specific production covers: overload-equal's
/// distinctness. With `m(Int, Int)` the family is closed under meets, so a default run takes
/// overload-equal and refutes the rule: `r(c(), one())` is stuck, recording the reading; a strict
/// run stops at the point, taking none. (Every default run over the family also lists
/// overload-covered-arguments#overload-equal, which its load records, its constructors
/// overloading constructors: `BackendDefinition::load_readings`.) Without it the policy picks
/// overload-equal-covered-only,
/// which states nothing there: the rule's match neither refutes nor matches and names the point
/// in both modes, taking no reading. (The run itself is not asserted there: `l` and `r` are then
/// free constructors, which readers of constructor freeness outside the matcher and the unifier
/// still separate.) Contrast: at `r(inj(one()), one())`, at `(Int, Int)`, which no production
/// more specific than both `l` and `r` covers in the family without `m`, the lift matches
/// (`X = one()`, `E = inj(one())`). The step uses two written sentences of the text and nothing
/// else: the overload axiom of `q` over `l` at `(one(), inj(one()))`,
/// `q(inj(one()), inj(one())) = l(one(), inj(one()))`, and that of `q` over `r` at
/// `(inj(one()), one())`, `q(inj(one()), inj(one())) = r(inj(one()), one())`. Each side's lift
/// is at a tuple its own production covers, so `l(one(), inj(one())) = r(inj(one()), one())`
/// holds under both picks. It holds only where those equations do, though: each equates an
/// application of the constructor `q` with one of the constructor `l` or `r` at arguments they
/// cover, which overload-covered-arguments' `distinct` denies (kk:t197-overload-ctor). `done()`
/// holds no variable, so the successor does not depend on the binding being the only one. So a
/// default run steps to `done()`, recording overload-covered-arguments#overload-equal and no
/// reading of overload-uncovered-arguments. A strict run takes none and does not step: its
/// match withholds the lift, and the unification it falls back on meets `l(X, E)` against
/// `r(inj(one()), one())`, roots of the family without a meet, where it stops at the subject,
/// open(overload-uncovered-arguments).
#[test]
fn a_lift_refuted_at_uncovered_arguments_follows_the_family_closure() {
    const UNCOVERED: &str = "go{}(r{}(c{}(), one{}()))";
    const MEET: &str = "go{}(r{}(inj{SortInt{}, SortExp{}}(one{}()), one{}()))";
    // The family's steps are written at `zero()` only (OVERREC-4C, Q43c): with every step written
    // as kompile writes it, the refutation is a consequence of the text's sentences and reads no
    // overload row (contrast at the end).
    let closed = overload_family_text_written(true, false, "");
    let subject = internal_term(&closed, UNCOVERED);
    let refuted = run(&closed, UNCOVERED, ReadingMode::Default);
    // `l`, `r` and `q` are rigid by `functional{}()` alone (kk:t397's `functional-axiom`): the
    // refutation rests on their roots being values' roots as well as on overload-equal. The
    // load's overload-covered-arguments#overload-equal is listed too.
    assert!(
        matches!(
            refuted.as_slice(),
            [leaf] if leaf.pattern.term == subject
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == [FUNCTIONAL_AXIOM, COVERED_OVERLOAD_EQUAL, OVERLOAD_EQUAL]
        ),
        "{refuted:#?}"
    );
    // The strict run takes no reading and does not step. Its step rests on both points, so
    // either is a valid stop; the run names the overload row's, at the subject, where the start's
    // simplification meets it first: `r(c(), one())` is left by `r`'s overload equation over `m`
    // only by `r`'s distinctness at the uncovered arguments (re-expected from the step's
    // Indeterminate stop, which the start's unpolled stop let the run reach). (A strict match
    // scope alone, below, names `functional-attribute-meaning`.)
    let strict = run(&closed, UNCOVERED, ReadingMode::Strict);
    assert!(
        stopped_at_start(&strict, &subject, "overload-uncovered-arguments"),
        "{strict:#?}"
    );

    let open = overload_family_text_written(false, false, "");
    let subject = internal_term(&open, UNCOVERED);
    let pattern = internal_term(&open, "go{}(l{}(X:SortInt{}, E:SortExp{}))");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let scope = ReadingScope::enter(mode);
        let result = match_terms_in_definition(MatchMode::Rewrite, &open, &pattern, &subject);
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{mode:?}: {result:?}"
        );
        // As in `a_run_at_uncovered_arguments_of_an_open_family_is_open`: the text writes no
        // no-confusion sentence of the members `l` and `r` (`load_members_unstated`), so their
        // clash is kk:t407's separation alone, which the family's policy leaves open; whether `l`
        // and `r` are rigid by `functional{}()` changes nothing in that answer, which takes no
        // reading of it (k-rust-a8's ruling (1) of 2026-12-04 on OVERREC-7). Both scopes name
        // the overload row, taking nothing (re-recorded on OVERREC-9 from `functional-axiom`
        // taken and, strict, the functional row's stop: those rested on the members' written
        // no-confusion sentence, read as values' roots).
        assert_eq!(
            (scope.readings(), scope.opened()),
            (
                Vec::new(),
                Some(OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS.into())
            ),
            "{mode:?}"
        );
    }

    let done = internal_term(&open, "done{}()");
    // The rule's root `l(X, E)` is read as a value's root against `r(...)` only because `l` is
    // rigid, by `functional{}()` alone: the default run takes `functional-axiom` for it, beside
    // the load's overload-covered-arguments#overload-equal under which it lifts. The strict run
    // takes neither: as above, its match withholds the lift and the unification it falls back on
    // stops at the subject, open(overload-uncovered-arguments), taking none. The end `done()`, at
    // a constructor term, also records `one-value` (kk:t400 asked at an end, ruling a8;
    // re-recorded).
    let lifted = run(&open, MEET, ReadingMode::Default);
    assert!(
        matches!(
            lifted.as_slice(),
            [leaf] if leaf.pattern.term == done
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == [ONE_VALUE, FUNCTIONAL_AXIOM, COVERED_OVERLOAD_EQUAL]
        ),
        "Default: {lifted:#?}"
    );
    let subject = internal_term(&open, MEET);
    let strict = run(&open, MEET, ReadingMode::Strict);
    assert!(
        open_at_overload_row(&strict, &subject),
        "Strict: {strict:#?}"
    );

    // Contrast (k-rust-a8's rulings Q38b, Q43c of 2026-12-04): in the family closed by `m` whose
    // every step is written as kompile writes it, `l(X, E)` against `r(c(), one())` lifts to `q`
    // by the text's own sentences, and the lifted pair is refuted by decomposing `q`, which no
    // written sentence states one way: that rests on `q`'s injectivity at uncovered arguments,
    // kk:t407's `overload-equal` (re-recorded, k-rust-a8's ruling OVLCLEAN-3 of 2026-12-04;
    // before, the written steps were taken to decide it and no overload-equal was recorded). The
    // default run is stuck at the subject recording it. The strict run stops at its start, now
    // first at overload-uncovered-arguments (was `functional-attribute-meaning`): the start's
    // simplification tries `r`'s written overload equation `r(inj(X), Y) = m(X, Y)` at
    // `r(c(), one())`, whose refutation decomposes `r`, no written sentence stating it one way.
    let written = overload_family_text(true);
    let subject = internal_term(&written, UNCOVERED);
    let refuted = run(&written, UNCOVERED, ReadingMode::Default);
    assert!(
        matches!(
            refuted.as_slice(),
            [leaf] if leaf.pattern.term == subject
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == [FUNCTIONAL_AXIOM, COVERED_OVERLOAD_EQUAL, OVERLOAD_EQUAL]
        ),
        "written: {refuted:#?}"
    );
    let strict = run(&written, UNCOVERED, ReadingMode::Strict);
    assert!(
        stopped_at_start(&strict, &subject, "overload-uncovered-arguments"),
        "written, Strict: {strict:#?}"
    );
}

/// A sentence one of whose equation's sides denotes the whole sort keeps an overload family from
/// being clean, as a bare variable side does (k-rust-a8's soundness probe OVLTOP of 2026-12-04;
/// `definition::side_ranging_sort`). Beside [`overload_family_text`]'s family closed by `m`, with
/// its steps written, a nullary function `k` of one value (its functional sentence written)
/// equated with `R`: `k() = R`. With `R` `\top{Exp}()` the sentence states that `Exp` has one
/// element, `k()`, so every member's term at `Exp` is `k()` while the sentence names no member;
/// `\not{Exp}(\bottom{Exp}())` and `\exists{Exp}(Z, Z)` denote the same, and `\or{Exp}(Z, done())`
/// equates `k()` with every `Z`; `\not(done())`, `\or(done(), \top)` and `\exists Z. \and(Z, \top)`
/// may hold members' terms too, and are counted as every side is that the check does not show to
/// hold none (k-rust-a8's direction of 2026-12-04). The query is `l(X, E)` against `r(c(), one())`, which
/// lifts to `q` and is refuted only by decomposing `q` at uncovered arguments: kk:t407's
/// `overload-equal`, which holds of a clean family alone.
///
/// KCore's ruling Q-O1..3 of 2026-12-04 (OVLTOP-2) closes the two exemptions OVLTOP left: an
/// application side counts at its result sort (`k() = go(Z)`, `go` an injective constructor no
/// member shares), unless it is a use equation's (`f(c()) = go(c())`, not `f(c()) = go(Z)`),
/// and a nested `\equals` in a predicate side is its own pair of sides
/// (`\ceil(go(c())) = \and(\equals(Z, done()), \top)` states `Z = done()`). Both were wrong
/// values before: clean, the match failing. `k() = done()` moved to unclean: `k`, of no
/// argument, is one way by its form, so no use.
///
/// - The family alone, and beside the use `f(c()) = go(c())`, the ceil sentence
///   `\ceil(go(c())) = \top` (whose sides are predicates and equate no two terms), the one with
///   the nested one-value form `\exists V. V = done()` (a count, exempt by form), or the
///   application and nested shapes at `Away`, a sort no member's result sort reaches at any of
///   their positions: clean, so a default match fails, recording overload-equal (and
///   `functional-axiom`, `l` and `r` being rigid by `functional{}()` alone). The use records
///   kk:t400's `one-value` too: its premise is exempt only because `go(c())` denotes one element
///   (KCore's premise rule of 2026-12-05, OVLTOP-4d).
/// - KCore's ruling TOPSIDEFIX-2 (OVLTOP-3): a side is read per position. `kb() = c2(Y)`, `c2`
///   injective from `Exp` into `Away`, at top sort `Away`, holds at every `Y` only where `Exp` is
///   one element, equating the members' terms: unclean (a wrong value before, clean), as is
///   `kb() = hop(c2(Y))`. KCore's ruling Q-O8 (OVLTOP-3b): below a function `fo` injective in
///   no reading, with no hook, whose values carry no equality down (`fo` free, `fo(X) = c3()`,
///   or `g(X) = fo(X)` beside it), `kb() = fo(Y)`, `Y` is not counted: clean. Where they carry
///   (`fo(X) = c2(X)`; `hop(W) = W`, or `g(W) = hop(W)` with `g(W) = W`, below
///   `kb() = hop(c2(Y))`), or `fo` is hooked or injective, `Y` counts: unclean (a wrong value
///   before, clean).
/// - Beside a variable side `k() = Z`, or `R` any of the whole-sort shapes above (written
///   `non-executable{}()`, since the load refuses an executable equation whose right side is
///   `\top`, `TopFunctionEquation`, and reads `\exists{Exp}(Z, Z)` there as no predicate), or
///   the application sides `k() = go(Z)`, `f(c()) = go(Z)` and `k() = done()`, or the nested
///   `\equals(Z, done())`: the family is
///   unclean, and the default match is left open, recording no overload-equal, at the
///   overload row (before the fix the whole-sort sides left the family clean and the match
///   failed: a wrong value). The executable `\or` side loads too; it and the executable variable
///   side leave the match open naming no point (their equation's right side holds a variable its
///   left side does not bind).
/// - KCore's ruling Q-O6 (OVLTOP-4): equalities asserted without `\equals` count.
///   `\ceil(\and(go(Z), k()))` is the pair `go(Z)`/`k()`, `\floor(k())` the pair `k()`/`\top`, and
///   a top-level `\or(k(), done())` the pair `\or(k(), done())`/`\top`: unclean. A no-junk
///   sentence in kompile's exact shape is exempt by form (clean); the same sentence listing `l`
///   at a fixed argument is not (unclean; a wrong value before, clean).
/// - A strict match is left open at `functional-attribute-meaning` in every case, clean or not,
///   taking nothing: it does not tell the family's cleanliness apart.
/// - The shapes the probe named that never load: a bare `\equals(c(), \top{Exp}())` is a theory
///   sentence the load does not read; an executable `k() = \top` and an overload axiom whose
///   right side is `\top` are `TopFunctionEquation`s.
#[test]
fn a_side_denoting_the_whole_sort_keeps_an_overload_family_unclean() {
    use k_rust_backend::definition::DefinitionError;
    use k_rust_backend::rule::{AxiomError, RulePatternError};
    const SUBJECT: &str = "go{}(r{}(c{}(), one{}()))";
    const PATTERN: &str = "go{}(l{}(X:SortInt{}, E:SortExp{}))";
    let equation = |right: &str, attributes: &str| {
        format!(
            r#"
  symbol k{{}}() : SortExp{{}} [function{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}}(Y:SortExp{{}}, \equals{{SortExp{{}}, R}}(Y:SortExp{{}}, k{{}}())) [functional{{}}()]
  axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \top{{R}}()),
      \equals{{SortExp{{}}, R}}(k{{}}(), \and{{SortExp{{}}}}({right}, \top{{SortExp{{}}}}()))) [{attributes}]
"#
        )
    };
    // A function `f` of one argument, one value at each, with the one equation `f(c()) = R`.
    let unary = |right: &str| {
        format!(
            r#"
  symbol f{{}}(SortExp{{}}) : SortExp{{}} [function{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}}(Y:SortExp{{}}, \equals{{SortExp{{}}, R}}(Y:SortExp{{}}, f{{}}(K0:SortExp{{}}))) [functional{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, c{{}}()), \top{{R}}())),
      \equals{{SortExp{{}}, R}}(f{{}}(X0:SortExp{{}}), \and{{SortExp{{}}}}({right}, \top{{SortExp{{}}}}()))) [non-executable{{}}()]
"#
        )
    };
    let load = |extra: &str| {
        let source = format!(
            "[]\nmodule MAIN\n{}\nendmodule []\n",
            overload_family_sentences(true, true, extra)
        );
        BackendDefinition::internalize(
            &with_constructor_axioms_outside_families(
                parse_definition(&source).expect("the definition parses"),
            ),
            "MAIN",
        )
    };
    let matching = |extra: &str, mode| {
        let definition = load(extra).expect("the definition loads");
        let scope = ReadingScope::enter(mode);
        let result = match_terms_in_definition(
            MatchMode::Rewrite,
            &definition,
            &internal_term(&definition, PATTERN),
            &internal_term(&definition, SUBJECT),
        );
        (result, scope.readings(), scope.opened())
    };
    const NON_EXECUTABLE: &str = "non-executable{}()";
    const TOP: &str = r"\top{SortExp{}}()";
    const NOT_BOTTOM: &str = r"\not{SortExp{}}(\bottom{SortExp{}}())";
    const EXISTS: &str = r"\exists{SortExp{}}(Z:SortExp{}, Z:SortExp{})";
    const OR: &str = r"\or{SortExp{}}(Z:SortExp{}, done{}())";
    // A ceil sentence `\ceil(go(c())) = \and(R, \top)` at `Exp`, and one whose sides and nested
    // `\equals` are at `Away`, a sort no member's result sort reaches.
    let ceil = |right: &str| {
        format!(
            r"  axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortExp{{}}, R}}(
      \ceil{{SortExp{{}}, SortExp{{}}}}(go{{}}(c{{}}())),
      \and{{SortExp{{}}}}({right}, \top{{SortExp{{}}}}()))) []
"
        )
    };
    // OVLTOP-4b (item 4): kompile's `K` and `KItem`, `Exp` below `KItem` by a subsort sentence,
    // so `K` embeds the members' terms through `kseq` and `inj{Exp,KItem}`; and a sort `Other`
    // that embeds none.
    const KSEQ: &str = r"  sort SortK{} []
  sort SortKItem{} []
  sort SortOther{} []
  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}(), injective{}()]
  symbol dotk{}() : SortK{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(Val:SortKItem{},
      \equals{SortKItem{}, R}(Val:SortKItem{}, inj{SortExp{}, SortKItem{}}(From:SortExp{})))
      [subsort{SortExp{}, SortKItem{}}()]
";
    // A nested `\equals` of the ceil sentence beside `KSEQ`.
    let kseq_ceil = |equals: &str| format!("{KSEQ}{}", ceil(equals));
    const AWAY: &str = r#"
  sort SortAway{} []
  symbol away{}() : SortAway{} [constructor{}(), functional{}()]
  symbol hop{}(SortAway{}) : SortAway{} [constructor{}(), functional{}(), injective{}()]
  symbol ka{}() : SortAway{} [function{}(), functional{}()]
  axiom{R} \exists{R}(Y:SortAway{}, \equals{SortAway{}, R}(Y:SortAway{}, ka{}())) [functional{}()]
  axiom{R} \implies{R}(\and{R}(\top{R}(), \top{R}()),
      \equals{SortAway{}, R}(ka{}(), \and{SortAway{}}(hop{}(W:SortAway{}), \top{SortAway{}}()))) [non-executable{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortAway{}, R}(
      \ceil{SortAway{}, SortAway{}}(hop{}(away{}())),
      \and{SortAway{}}(\equals{SortAway{}, SortAway{}}(W:SortAway{}, away{}()), \top{SortAway{}}()))) []
"#;
    // OVLTOP-3 (KCore's ruling TOPSIDEFIX-2): `away`'s equation with its argument at `Exp`,
    // `kb() = R` with `c2` injective from `Exp` into `Away`, beside `extra`: the declarations of
    // `fo : Exp -> Away` and `hop : Away -> Away` the case reads, and their equations.
    // OVLTOP-4 (KCore's ruling Q-O10): `away_free` declares no `c2`, so that no one-way symbol
    // reaches `Exp` from `Away`, and `Away` reaches no member.
    let away_free = |extra: &str, right: &str| {
        format!(
            r#"
  sort SortAway{{}} []
  symbol away{{}}() : SortAway{{}} [constructor{{}}(), functional{{}}()]
  symbol c3{{}}() : SortAway{{}} [constructor{{}}(), functional{{}}()]
  symbol kb{{}}() : SortAway{{}} [function{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}}(Y:SortAway{{}}, \equals{{SortAway{{}}, R}}(Y:SortAway{{}}, kb{{}}())) [functional{{}}()]
  axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \top{{R}}()),
      \equals{{SortAway{{}}, R}}(kb{{}}(), \and{{SortAway{{}}}}({right}, \top{{SortAway{{}}}}()))) [non-executable{{}}()]
{extra}"#
        )
    };
    let away_argument = |extra: &str, right: &str| {
        away_free(
            &format!(
                "  symbol c2{{}}(SortExp{{}}) : SortAway{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]\n{extra}"
            ),
            right,
        )
    };
    // OVLTOP-4 (KCore's ruling Q-O11): `hu : Away, Away -> Away` with `attributes`, the
    // constructor `eu`, and the function `gc : Exp -> Away`, which a ceil sentence names
    // inside `\ceil`, at no pair's root.
    let hu = |attributes: &str| {
        format!(
            r#"  symbol eu{{}}() : SortAway{{}} [constructor{{}}(), functional{{}}()]
  symbol hu{{}}(SortAway{{}}, SortAway{{}}) : SortAway{{}} {attributes}
  symbol gc{{}}(SortExp{{}}) : SortAway{{}} [function{{}}()]
  axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortAway{{}}, R}}(
      \ceil{{SortAway{{}}, SortAway{{}}}}(gc{{}}(V:SortExp{{}})),
      \and{{SortAway{{}}}}(\top{{SortAway{{}}}}(), \top{{SortAway{{}}}}()))) []
"#
        )
    };
    const HU_GC_Y: &str = "hu{}(gc{}(Y:SortExp{}), eu{}())";
    const FO: &str = "  symbol fo{}(SortExp{}) : SortAway{} [function{}()]\n";
    const FO_HOOKED: &str =
        "  hooked-symbol fo{}(SortExp{}) : SortAway{} [function{}(), hook{}(\"TEST.fo\")]\n";
    const HOP_CONSTRUCTOR: &str = "  symbol hop{}(SortAway{}) : SortAway{} [constructor{}(), functional{}(), injective{}()]\n";
    const HOP: &str = "  symbol hop{}(SortAway{}) : SortAway{} [function{}()]\n";
    const HOP_INJECTIVE: &str =
        "  symbol hop{}(SortAway{}) : SortAway{} [function{}(), injective{}()]\n";
    const HOP_HOOKED: &str =
        "  hooked-symbol hop{}(SortAway{}) : SortAway{} [function{}(), hook{}(\"TEST.hop\")]\n";
    // `head(X) = R`, `X` at `sort`, in kompile's shape: `X0 \in X` in the premise; written
    // `non-executable{}()`, so that every unclean case's match names the overload row.
    let head_equation = |head: &str, sort: &str, right: &str| {
        format!(
            r#"  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{{sort}, R}}(X0:{sort}, X:{sort}), \top{{R}}())),
      \equals{{SortAway{{}}, R}}({head}{{}}(X0:{sort}), \and{{SortAway{{}}}}({right}, \top{{SortAway{{}}}}()))) [non-executable{{}}()]
"#
        )
    };
    let with_fo = |equation: &str| format!("{FO}{}", head_equation("fo", "SortExp{}", equation));
    let with_hop =
        |equation: &str| format!("{HOP}{}", head_equation("hop", "SortAway{}", equation));
    const FO_Y: &str = "fo{}(Y:SortExp{})";
    const HOP_C2_Y: &str = "hop{}(c2{}(Y:SortExp{}))";
    // `g`, a function at `fo`'s or `hop`'s argument sort, whose equation's right side is
    // `fo(X)` or `hop(X)`.
    let caller = |sort: &str, callee: &str| {
        format!(
            "  symbol g{{}}({sort}) : SortAway{{}} [function{{}}()]\n{}",
            head_equation("g", sort, &format!("{callee}{{}}(X:{sort})"))
        )
    };
    // OVLTOP-4 (KCore's ruling Q-O6): `k` with its one-value sentence alone, no equation.
    const K_ALONE: &str = r"  symbol k{}() : SortExp{} [function{}(), functional{}()]
  axiom{R} \exists{R}(Y:SortExp{}, \equals{SortExp{}, R}(Y:SortExp{}, k{}())) [functional{}()]
";
    // A no-junk sentence at `Exp` listing every constructor and member there and the injection
    // from `Int`, in kompile's shape but for `l`'s alternative, `LALT`.
    const NO_JUNK: &str = r"  axiom{} \or{SortExp{}}(
      c{}(),
      done{}(),
      \exists{SortExp{}}(X0:SortExp{}, go{}(X0:SortExp{})),
      \exists{SortExp{}}(X0:SortExp{}, \exists{SortExp{}}(X1:SortExp{}, q{}(X0:SortExp{}, X1:SortExp{}))),
      LALT,
      \exists{SortExp{}}(X0:SortExp{}, \exists{SortExp{}}(X1:SortInt{}, r{}(X0:SortExp{}, X1:SortInt{}))),
      \exists{SortExp{}}(X0:SortInt{}, \exists{SortExp{}}(X1:SortInt{}, m{}(X0:SortInt{}, X1:SortInt{}))),
      \exists{SortExp{}}(Val:SortInt{}, inj{SortInt{}, SortExp{}}(Val:SortInt{})),
      \bottom{SortExp{}}()
    ) [constructor{}()]
";
    let no_junk = |l_alternative: &str| NO_JUNK.replace("LALT", l_alternative);
    // OVLTOP-4b (a8's ruling 2): a rewrite at `Exp` whose left side holds the equality
    // `l(X, E) = c()` over a member's term, with the right side `right`.
    let rewrite_equal = |right: &str| {
        format!(
            r"  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(done{{}}(), \equals{{SortExp{{}}, SortExp{{}}}}(l{{}}(X:SortInt{{}}, E:SortExp{{}}), c{{}}())),
      {right}) []
"
        )
    };
    // The same left side under a next claim `\implies(φ, \next(right))`.
    let next_equal = |right: &str| {
        format!(
            r"  axiom{{}} \implies{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(done{{}}(), \equals{{SortExp{{}}, SortExp{{}}}}(l{{}}(X:SortInt{{}}, E:SortExp{{}}), c{{}}())),
      \next{{SortExp{{}}}}({right})) []
"
        )
    };
    // OVLTOP-4c (a8's item 3): `\implies(\not(Z = c()), claim)` on the spine, written
    // `constructor{}()`, which the load needs to read an `\implies` axiom with no equation claim.
    let premise_implies = |claim: &str| {
        format!(
            r"  axiom{{}} \implies{{SortExp{{}}}}(
      \not{{SortExp{{}}}}(\equals{{SortExp{{}}, SortExp{{}}}}(Z:SortExp{{}}, c{{}}())),
      {claim}) [constructor{{}}()]
"
        )
    };
    // OVLTOP-4d (KCore's premise rule of 2026-12-05): the function `fz : Exp -> B`, of no
    // one-value fact (at most one value, `function{}()`'s convention), its values at `B`, a sort no member's term reaches, so that its right
    // sides count nothing whatever the use test gives; `ft`, total, and `pz`, partial, at
    // `Exp`; and an equation `head(argument) = right` at `sort` under `premise`, with
    // `attributes`.
    const PREMISED_HEADS: &str = r"  sort SortB{} []
  symbol tb{}() : SortB{} [constructor{}(), functional{}()]
  symbol fb{}() : SortB{} [constructor{}(), functional{}()]
  symbol fz{}(SortExp{}) : SortB{} [function{}()]
  symbol ft{}(SortExp{}) : SortExp{} [function{}(), total{}()]
  symbol pz{}(SortExp{}) : SortExp{} [function{}()]
";
    let premised = |head: &str, argument: &str, premise: &str, right: &str, attributes: &str| {
        let sort = if head == "fz" { "SortB" } else { "SortExp" };
        format!(
            r"  axiom{{R}} \implies{{R}}({premise},
      \equals{{{sort}{{}}, R}}({head}{{}}({argument}), \and{{{sort}{{}}}}({right}, \top{{{sort}{{}}}}()))) [{attributes}]
"
        )
    };
    // In kompile's shape: the requires clause `Z` is not `c()` of a nullary head; the same of
    // the argument `X0`, bound by `X0 \in X`; and no requires clause beside that binding.
    const NULLARY_NOT_C: &str =
        r"\and{R}(\not{R}(\equals{SortExp{}, R}(Z:SortExp{}, c{}())), \top{R}())";
    const REQUIRES_NOT_C: &str = r"\and{R}(\not{R}(\equals{SortExp{}, R}(X:SortExp{}, c{}())),
      \and{R}(\in{SortExp{}, R}(X0:SortExp{}, X:SortExp{}), \top{R}()))";
    const TOP_BINDS: &str =
        r"\and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, X:SortExp{}), \top{R}()))";
    const DONE_TOP: &str = r"\and{SortExp{}}(done{}(), \top{SortExp{}}())";
    const BOTTOM: &str = r"\bottom{SortExp{}}()";
    const BOTTOM_B: &str = r"\bottom{SortB{}}()";
    // `X0` bound below the constructor `go`, and `fz`'s domain sentence, its domain the whole
    // sort (a8's ruling 1 of 2026-12-05, OVLTOP-4d).
    const GO_BINDS: &str = r"\and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, go{}(X:SortExp{})), \top{R}()))";
    const FZ_DOMAIN: &str = r"  axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortB{}, R}(fz{}(I:SortExp{})), \top{R}())) []
";
    // A rewrite at `Away` naming `fo` in its left side, with the right side `right`.
    let fo_rewrite = |right: &str| {
        format!(
            r"  axiom{{}} \rewrites{{SortAway{{}}}}(
      \and{{SortAway{{}}}}(fo{{}}(c{{}}()), \top{{SortAway{{}}}}()),
      {right}) []
"
        )
    };
    const AWAY_TOP: &str = r"\and{SortAway{}}(away{}(), \top{SortAway{}}())";
    // OVLTOP-4b (a8's ruling 3): an inert rewrite writing `inj{Exp,Away}`, an injection no
    // subsort licenses.
    const INJ_REWRITE: &str = r"  axiom{} \rewrites{SortAway{}}(
      \and{SortAway{}}(inj{SortExp{}, SortAway{}}(c{}()), \top{SortAway{}}()),
      \and{SortAway{}}(away{}(), \top{SortAway{}}())) []
";
    // OVLTOP-4c (a8's item 1 (a)): the rewrite of `rewrite_equal(DONE_TOP)` under `\not`
    // (written `constructor{}()`, which the load needs to read a `\not` axiom).
    let rewrite_under_not = format!(
        r"  axiom{{}} \not{{SortExp{{}}}}(\rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(done{{}}(), \equals{{SortExp{{}}, SortExp{{}}}}(l{{}}(X:SortInt{{}}, E:SortExp{{}}), c{{}}())),
      {DONE_TOP})) [constructor{{}}()]
"
    );
    // OVLTOP-4c (a8's item 1 (b)): a `\next` under `\not` at `Away`, a sort no member's term
    // reaches without `c2`: the sentence itself counts nothing.
    const NOT_NEXT_AWAY: &str = r"  axiom{} \not{SortAway{}}(\next{SortAway{}}(
      \and{SortAway{}}(away{}(), \top{SortAway{}}()))) [constructor{}()]
";
    // OVLTOP-4c (a8's item 1 (c)): `kf`, whose one value rests on `functional{}()` alone
    // (kk:t397's reading `functional-axiom`), no one-value sentence written.
    const KF: &str = "  symbol kf{}() : SortExp{} [function{}(), functional{}()]\n";
    const KF_TOP: &str = r"\and{SortExp{}}(kf{}(), \top{SortExp{}}())";
    const K_TOP: &str = r"\and{SortExp{}}(k{}(), \top{SortExp{}}())";
    let clean = [
        ("family alone", String::new()),
        // OVLTOP-4 (KCore's ruling Q-O6 (4)): kompile's no-junk sentence, every generator over
        // all its arguments, asserts coverage and no sharing: exempt by form.
        (
            "kompile no-junk",
            no_junk(
                r"\exists{SortExp{}}(X0:SortInt{}, \exists{SortExp{}}(X1:SortExp{}, l{}(X0:SortInt{}, X1:SortExp{})))",
            ),
        ),
        ("ceil", ceil(r"\top{SortExp{}}()")),
        // OVLTOP-4c (a8's item 2): `\ceil(go(Z))` holds at every `Z`, forcing nothing.
        // Contrast: "ceil over an and below a constructor".
        (
            "ceil over a constructor",
            ceil(r"\ceil{SortExp{}, SortExp{}}(go{}(Z:SortExp{}))"),
        ),
        // OVLTOP-4b (item 4): `I = J` at `Other`, a sort that embeds no member's term.
        (
            "variables at a sort embedding no member",
            kseq_ceil(r"\equals{SortOther{}, SortExp{}}(I:SortOther{}, J:SortOther{})"),
        ),
        // OVLTOP-2: the same shapes as the application and nested sides below, at `Away`.
        ("away", AWAY.to_owned()),
        // OVLTOP-3: below an opaque function `fo`, injective in no reading, no hook, whose
        // equations carry no equality down (KCore Q-O8), `kb() = fo(Y)` states only that `fo`
        // takes one value at every `Y`, equating no two of them: `Y` is not counted, `fo(Y)`
        // counts at `Away` alone. So with `fo` free, with `fo(X) = c3()`, and below a free
        // opaque `hf : Far -> Away` over `cf`, injective from `Exp` into `Far`. Moved (cause:
        // OVLTOP-4, KCore Q-O10): written beside `c2`, injective from `Exp` into `Away`, each is
        // unclean, `Away` reaching `Exp` through `c2`, and `fo(Y)`'s own position at `Away`
        // counting there; so these are written without `c2` (`away_free`), and the depth-2 case
        // through a sort `Far` that `hf`, opaque, does not make `Away` reach.
        ("away opaque argument", away_free(FO, FO_Y)),
        // OVLTOP-4d: `kb() = fo(Y)` names `fo`, which so fails the premise rule's (1), and
        // `fo`'s premise is read: its `X0 \in X`, two bare variables, only binds `X0` and asserts
        // nothing (a8's answer (a) of 2026-12-05). Contrasts: "away opaque argument bound
        // twice", "away opaque argument bound under a symbol".
        (
            "away opaque argument, constant equation",
            away_free(&with_fo("c3{}()"), FO_Y),
        ),
        (
            "away opaque argument depth 2",
            away_free(
                r"  sort SortFar{} []
  symbol cf{}(SortExp{}) : SortFar{} [constructor{}(), functional{}(), injective{}()]
  symbol hf{}(SortFar{}) : SortAway{} [function{}()]
",
                "hf{}(cf{}(Y:SortExp{}))",
            ),
        ),
        // OVLTOP-3b: `g(X) = fo(X)` with `fo(X) = c3()` and `kb() = g(Y)`: `g`'s one value
        // is `fo(X)`, below which nothing is counted, so `g` stops too.
        (
            "away opaque argument through a caller",
            away_free(
                &format!("{}{}", with_fo("c3{}()"), caller("SortExp{}", "fo")),
                "g{}(Y:SortExp{})",
            ),
        ),
        // OVLTOP-4 (KCore's ruling Q-O11): `kb() = hu(gc(Y), eu())`, `hu` a free function:
        // `hu` stops, so `gc(Y)` is not walked, though `gc` does not stop (its ceil sentence
        // names it outside a pair's root).
        (
            "away unit contrast",
            away_free(&hu("[function{}()]"), HU_GC_Y),
        ),
        // OVLTOP-4b (a8's ruling 2): a rewrite or next claim whose next state, `done()`, is
        // nonempty at every valuation is satisfied by a transition relation taking every element
        // to every element, whatever its left side's equality: it asserts nothing.
        ("rewrite equal to done", rewrite_equal(DONE_TOP)),
        // OVLTOP-4b (a8's ruling 3): `kb() = W` makes `Away` one element, which reaches no
        // member without `c2`. Contrast: "away variable side beside a written injection".
        (
            "away variable side without c2",
            away_free("", "W:SortAway{}"),
        ),
        // A rewrite that asserts nothing gives `fo` no value and does not strike it.
        (
            "away opaque argument named in an inert rewrite",
            away_free(&format!("{FO}{}", fo_rewrite(AWAY_TOP)), FO_Y),
        ),
        // A next axiom loads only beside a rewrite of its sides (`NextNotEntailed`).
        (
            "next equal to done",
            rewrite_equal(DONE_TOP) + &next_equal(DONE_TOP),
        ),
        // OVLTOP-2: a nested one-value form `\exists V. V = done()` states a count, exempt by
        // form (`V` would count at `Exp` otherwise).
        (
            "ceil one value",
            ceil(
                r"\exists{SortExp{}}(V:SortExp{}, \equals{SortExp{}, SortExp{}}(V:SortExp{}, done{}()))",
            ),
        ),
        // OVLTOP-4c (a8's item 3): a premise beside a claim that can hold conditions it and
        // asserts nothing. Contrast: "implies bottom".
        ("implies top", premise_implies(r"\top{SortExp{}}()")),
        // OVLTOP-4d (KCore's premise rule of 2026-12-05): kompile's ordinary equation with a
        // requires clause, `fz(X0) = tb()` where `X \= c()`, `fz` opaque and of at most one
        // value (`function{}()`, kk:t244; a8's answer (b) of 2026-12-05), `tb()` at most one
        // element: the premise is exempt, so clean, as before. Contrasts: "requires clause
        // beside an overlapping equation", "requires clause beside two values at an at-most-one
        // head".
        (
            "requires clause beside an opaque head",
            format!(
                "{PREMISED_HEADS}{}",
                premised("fz", "X0:SortExp{}", REQUIRES_NOT_C, "tb{}()", "")
            ),
        ),
        // KCore's binding whitelist (d): `fz(X) = tb()` where `X \= c()`, beside the `[owise]`
        // `fz(Y) = fb()`, which overlaps it but is of another number, so kk:t12-eq-priority-owise's
        // restriction separates them: the premise is exempt. Contrast: "requires clause beside
        // an overlapping equation of its number".
        (
            "requires clause beside an owise sibling",
            format!(
                "{PREMISED_HEADS}{}{}",
                premised("fz", "X0:SortExp{}", REQUIRES_NOT_C, "tb{}()", ""),
                premised("fz", "X0:SortExp{}", TOP_BINDS, "fb{}()", "owise{}()")
            ),
        ),
        // a8's answer (b): `fz(X0) = \or(tb(), fb())` under a premise that only binds `X0`:
        // `fz` is not exempt (two values at a head of at most one), its premise is read and
        // asserts nothing, and its right side, at `B`, counts nothing: clean. So in "requires
        // clause beside two values at an at-most-one head" the requires clause alone counts.
        (
            "binding beside two values at an at-most-one head",
            format!(
                "{PREMISED_HEADS}{}",
                premised(
                    "fz",
                    "X0:SortExp{}",
                    TOP_BINDS,
                    r"\or{SortB{}}(tb{}(), fb{}())",
                    NON_EXECUTABLE
                )
            ),
        ),
        // a8's answer (b): `fz(X0) = \bottom` under `X0 \in go(X)`, `fz` of at most one value
        // (`function{}()`): an empty right side is a value `fz` may have, so the premise is
        // exempt and `X0 \in go(X)` is not read. Contrast: "domain beside an empty value".
        (
            "binding under a symbol beside an empty value",
            format!(
                "{PREMISED_HEADS}{}",
                premised("fz", "X0:SortExp{}", GO_BINDS, BOTTOM_B, NON_EXECUTABLE)
            ),
        ),
        // a8's ruling 1 of 2026-12-05 (OVLTOP-4d): the domain sentence `\ceil(fz(I)) = \top`,
        // wider than every premise region, stands beside `fz`'s equation in condition (1); with
        // it `fz` has a value everywhere, and `tb()` is exactly one element: exempt, clean. Its
        // contrast: "domain beside an empty value".
        (
            "domain beside one value",
            format!(
                "{PREMISED_HEADS}{FZ_DOMAIN}{}",
                premised("fz", "X0:SortExp{}", GO_BINDS, "tb{}()", NON_EXECUTABLE)
            ),
        ),
        // OVLTOP-4c (a8's item 1 (c)): a next state built of `k`, whose one value a written
        // one-value sentence states: inert, as "rewrite equal to done". Contrast: "rewrite equal
        // to a functional-alone symbol".
        (
            "rewrite equal to a written one value",
            format!("{K_ALONE}{}", rewrite_equal(K_TOP)),
        ),
    ];
    let unclean = [
        ("variable", equation("Z:SortExp{}", "")),
        (
            "non-executable variable",
            equation("Z:SortExp{}", NON_EXECUTABLE),
        ),
        ("top", equation(TOP, NON_EXECUTABLE)),
        ("not bottom", equation(NOT_BOTTOM, NON_EXECUTABLE)),
        ("exists", equation(EXISTS, NON_EXECUTABLE)),
        ("or", equation(OR, NON_EXECUTABLE)),
        ("executable or", equation(OR, "")),
        (
            "not done",
            equation(r"\not{SortExp{}}(done{}())", NON_EXECUTABLE),
        ),
        (
            "or done top",
            equation(
                r"\or{SortExp{}}(done{}(), \top{SortExp{}}())",
                NON_EXECUTABLE,
            ),
        ),
        (
            "exists and",
            equation(
                r"\exists{SortExp{}}(Z:SortExp{}, \and{SortExp{}}(Z:SortExp{}, \top{SortExp{}}()))",
                NON_EXECUTABLE,
            ),
        ),
        // OVLTOP-2 (KCore's ruling Q-O1..3): an application side counts at its sort, a
        // constructor head no member shares too; `k` is no use (`Z` is free on the right).
        ("application", equation("go{}(Z:SortExp{})", NON_EXECUTABLE)),
        ("no use", unary("go{}(Z:SortExp{})")),
        // OVLTOP-4b (a8's ruling 1): an `\and` side is read at every operand.
        // `f(c()) = \and(go(c()), done(), \top)` equates `f(c())` with `done()` too, so
        // `go(c())` with `done()`; the use reads its first operand alone, and the second
        // counts at `Exp`. Was clean (only the first operand was read): a wrong value. Its
        // contrast without the second operand is "use" (clean).
        ("use and", unary("go{}(c{}()), done{}()")),
        // Moved: clean before (cause: OVLTOP-2). `k` takes no argument, so it is one way by
        // its form (`StatedSymbolFacts::one_way`), injective under a reading, and no use by
        // item (i): its application `k()` counts at `Exp`, as every application side does.
        // Over-unclean: the sentence only gives `k` a value.
        ("k() = done()", equation("done{}()", "")),
        // OVLTOP-2: the nested `\equals(Z, done())` states `Z = done()` wherever `go(c())` has
        // a value; its variable side counts.
        (
            "ceil nested equals",
            ceil(r"\equals{SortExp{}, SortExp{}}(Z:SortExp{}, done{}())"),
        ),
        // OVLTOP-4b (item 4): `I = J`, universal at `K`, makes `K` one element, and `K` embeds
        // the members' terms through `kseq(inj{Exp,KItem}(..), ..)`: `K` reaches `KItem` through
        // `kseq` (Q-O10's closure), and `Exp` is below `KItem`. Unclean already at 0f1a6bb757:
        // the hole is closed by Q-O10 and the per-position rule.
        (
            "variables at a sort embedding members",
            kseq_ceil(r"\equals{SortK{}, SortExp{}}(I:SortK{}, J:SortK{})"),
        ),
        // OVLTOP-4b (KCore's ruling (d)): `\exists K. I = kseq(inj(K), dotk)`, `I` universal at
        // `K`, a member-reached sort: the pair `I`/`kseq(..)` counts `I` (and the `\exists`-bound
        // `K` at `Exp`). Unclean before too: no exemption reached it.
        (
            "exists kseq",
            kseq_ceil(
                r"\exists{SortExp{}}(K:SortExp{}, \equals{SortK{}, SortExp{}}(I:SortK{}, kseq{}(inj{SortExp{}, SortKItem{}}(K:SortExp{}), dotk{}())))",
            ),
        ),
        // KCore's ruling (d): the one-value form `\exists V. V = t` is exempt only where `t` is a
        // head over pairwise different element variables. `\exists V. V = go(\and(Z, done()))`
        // states that `Z` and `done()` share an element; `V` now counts at `Exp`. Was clean
        // (any application `t` was exempt, and only `t`'s nested equalities read): a wrong
        // value. Contrast: "ceil one value" (`\exists V. V = done()`, clean).
        (
            "exists one value over an and",
            ceil(
                r"\exists{SortExp{}}(V:SortExp{}, \equals{SortExp{}, SortExp{}}(V:SortExp{}, go{}(\and{SortExp{}}(Z:SortExp{}, done{}()))))",
            ),
        ),
        // OVLTOP-3 (KCore's ruling TOPSIDEFIX-2): `kb() = c2(Y)` holds at every `Y` only where
        // `Exp` is one element (`c2` injective), equating the members' terms, though `Away`, the
        // side's top sort, reaches no member: `Y` counts at its own sort. Was clean, the match
        // failing recording overload-equal: a wrong value. Below `hop` too.
        ("away argument", away_argument("", "c2{}(Y:SortExp{})")),
        (
            "away argument depth 2",
            away_argument(HOP_CONSTRUCTOR, HOP_C2_Y),
        ),
        // OVLTOP-3 (KCore Q-O8): the walk stops at a function's arguments only where its own
        // equations carry no equality down. `fo(X) = c2(X)` with `kb() = fo(Y)` gives
        // `c2(Y1) = c2(Y2)`, so `Y1 = Y2`; `hop(W) = W` with `kb() = hop(c2(Y))` the same,
        // though `W` is at `Away` (KCore's `fo(X) = X`, with `X`'s sort below `fo`'s result
        // sort, is unclean at its top sort already, the sort reaching the members). A hooked
        // symbol, or one injective in a reading, may be injective: not stopped either.
        (
            "away argument carried down",
            away_argument(&with_fo("c2{}(X:SortExp{})"), FO_Y),
        ),
        ("away argument hooked", away_argument(FO_HOOKED, FO_Y)),
        (
            "away argument depth 2 carried down",
            away_argument(&with_hop("X:SortAway{}"), HOP_C2_Y),
        ),
        (
            "away argument depth 2 injective",
            away_argument(HOP_INJECTIVE, HOP_C2_Y),
        ),
        (
            "away argument depth 2 hooked",
            away_argument(HOP_HOOKED, HOP_C2_Y),
        ),
        // OVLTOP-3b: `g(W) = hop(W)` and `g(W) = W` make `hop` the identity, though no
        // equation of `hop` is written: `hop` takes `g`'s values, which carry down.
        (
            "away argument depth 2 through a carrying caller",
            away_argument(
                &format!(
                    "{HOP}{}{}",
                    caller("SortAway{}", "hop"),
                    head_equation("g", "SortAway{}", "X:SortAway{}")
                ),
                HOP_C2_Y,
            ),
        ),
        // OVLTOP-4 (KCore's ruling Q-O6 (1)): `\ceil(\and(go(Z), k()))` asserts that `go(Z)`
        // and `k()` share an element, the pair `go(Z)`/`k()`, in the ceil sentence's predicate
        // pair, which is itself not counted. Was clean, the match failing recording
        // overload-equal: a wrong value.
        (
            "ceil and",
            format!(
                "{K_ALONE}{}",
                ceil(r"\ceil{SortExp{}, SortExp{}}(\and{SortExp{}}(go{}(Z:SortExp{}), k{}()))")
            ),
        ),
        // OVLTOP-4c (a8's item 2): an `\and` at any depth inside a `\ceil` argument.
        // `\ceil(go(\and(Z, done())))`, asserted at every `Z`, needs `\and(Z, done())` nonempty,
        // so `Z = done()` at every `Z`. Was clean (only an `\and` at the `\ceil`'s root was
        // read): a wrong value. Contrast: "ceil over a constructor" (no `\and`, clean).
        (
            "ceil over an and below a constructor",
            ceil(r"\ceil{SortExp{}, SortExp{}}(go{}(\and{SortExp{}}(Z:SortExp{}, done{}())))"),
        ),
        // The same below a side whose walk stops: `kb() = fo(\and(Z, done()))`, `kb()` one
        // value, needs the `\and` nonempty, though `fo` is opaque. Was clean: a wrong value.
        // Contrast: "away opaque argument" (clean).
        (
            "away opaque argument over an and",
            away_free(FO, r"fo{}(\and{SortExp{}}(Z:SortExp{}, done{}()))"),
        ),
        // OVLTOP-4c (a8's item 3): `\implies(\not(Z = c()), \bottom)` is `Z = c()` at every
        // `Z`: the premise is exempt as a requires clause only beside a claim that can hold.
        // Was clean (every spine premise was passed over): a wrong value. Contrast: "implies
        // top" (clean).
        ("implies bottom", premise_implies(r"\bottom{SortExp{}}()")),
        // OVLTOP-4d, KCore's counterexamples to the interim rule (2026-12-05): a premise counts
        // unless its claim is an equation of a head that passes conditions (1) and (2).
        // `fz(X) = tb()` where `X \= c()`, beside `fz(Y) = fb()`, `tb()` and `fb()` apart:
        // the two equations overlap, so `fz` fails (1), and the sentences state `X = c()` at
        // every `X`. Was clean (the premise passed over): a wrong value. The right sides, at
        // `B`, count nothing: the premise alone moves it.
        (
            "requires clause beside an overlapping equation",
            format!(
                "{PREMISED_HEADS}{}{}",
                premised(
                    "fz",
                    "X0:SortExp{}",
                    REQUIRES_NOT_C,
                    "tb{}()",
                    NON_EXECUTABLE
                ),
                premised("fz", "X0:SortExp{}", TOP_BINDS, "fb{}()", NON_EXECUTABLE)
            ),
        ),
        // The same, executable and of one number: no clash, and kk:t12's restriction separates
        // nothing. Contrast: "requires clause beside an owise sibling" (clean).
        (
            "requires clause beside an overlapping equation of its number",
            format!(
                "{PREMISED_HEADS}{}{}",
                premised("fz", "X0:SortExp{}", REQUIRES_NOT_C, "tb{}()", ""),
                premised("fz", "X0:SortExp{}", TOP_BINDS, "fb{}()", "")
            ),
        ),
        // `ft(X) = pz(X)` where `X \= c()`, `ft` total and `pz` partial: `ft` has one value
        // and `pz(X)` may have none, so (2) fails, and the sentence states `X = c()` wherever
        // `pz(X)` is empty. Was clean: a wrong value.
        (
            "total head beside a partial right side",
            format!(
                "{PREMISED_HEADS}{}",
                premised(
                    "ft",
                    "X0:SortExp{}",
                    REQUIRES_NOT_C,
                    "pz{}(X0:SortExp{})",
                    NON_EXECUTABLE
                )
            ),
        ),
        // a8's answer (b) of 2026-12-05: `fz(X) = \or(tb(), fb())` where `X \= c()`, `fz` of at
        // most one value by `function{}()` (kk:t244) and its one equation: a right side of two
        // elements contradicts that count, so the claim is false and the sentence states
        // `X = c()` at every `X`. Was clean (no one-value fact on `fz`, any right side): a wrong
        // value. Contrast: "requires clause beside an opaque head" (`tb()`, clean).
        (
            "requires clause beside two values at an at-most-one head",
            format!(
                "{PREMISED_HEADS}{}",
                premised(
                    "fz",
                    "X0:SortExp{}",
                    REQUIRES_NOT_C,
                    r"\or{SortB{}}(tb{}(), fb{}())",
                    NON_EXECUTABLE
                )
            ),
        ),
        // a8's ruling 1 of 2026-12-05 (OVLTOP-4d): beside the domain sentence `\ceil(fz(I)) =
        // \top`, `fz` has a value at every argument, so `fz(X0) = \bottom` under `X0 \in go(X)`
        // is false wherever the premise holds and states `X0 \notin go(X)`: the premise is read,
        // `X0` the whole sort `Exp`. Contrasts: "domain beside one value", "binding under a
        // symbol beside an empty value" (no domain sentence).
        (
            "domain beside an empty value",
            format!(
                "{PREMISED_HEADS}{FZ_DOMAIN}{}",
                premised("fz", "X0:SortExp{}", GO_BINDS, BOTTOM_B, NON_EXECUTABLE)
            ),
        ),
        // `k() = \bottom` where `Z \= c()`, `k` of one value: the claim is false, so the
        // sentence states `Z = c()` at every `Z`. Was clean: a wrong value.
        (
            "requires clause beside an empty value",
            format!(
                "{K_ALONE}{}",
                premised("k", "", NULLARY_NOT_C, BOTTOM, NON_EXECUTABLE)
            ),
        ),
        // a8's answer (a) of 2026-12-05 (OVLTOP-4d): `X0 \in X`, two bare element variables, only
        // binds `X0`, asserting nothing, which keeps "away opaque argument, constant equation"
        // clean though `kb() = fo(Y)` names `fo`, failing (1). A symbol on one side counts:
        // `X0 \in go(X)` is the pair `X0`/`go(X)`, `X0` the whole sort `Exp`: unclean,
        // over-unclean (`fo(go(X)) = c3()` states nothing of `Exp`), the sound direction.
        (
            "away opaque argument bound under a symbol",
            away_free(
                &format!(
                    "{FO}{}",
                    r"  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, go{}(X:SortExp{})), \top{R}())),
      \equals{SortAway{}, R}(fo{}(X0:SortExp{}), \and{SortAway{}}(c3{}(), \top{SortAway{}}()))) [non-executable{}()]
"
                ),
                FO_Y,
            ),
        ),
        // A second binding of `X0`, `X0 \in W`, is `X \in W` once the first is
        // taken, two variables at `Exp`, and is read: unclean, over-unclean (the sentences state
        // nothing of `Exp`), the sound direction.
        (
            "away opaque argument bound twice",
            away_free(
                &format!(
                    "{FO}{}",
                    r"  axiom{R} \implies{R}(
      \and{R}(\in{SortExp{}, R}(X0:SortExp{}, W:SortExp{}),
        \and{R}(\in{SortExp{}, R}(X0:SortExp{}, X:SortExp{}), \top{R}())),
      \equals{SortAway{}, R}(fo{}(X0:SortExp{}), \and{SortAway{}}(c3{}(), \top{SortAway{}}()))) [non-executable{}()]
"
                ),
                FO_Y,
            ),
        ),
        // OVLTOP-4c (a8's item 1), one case per condition of the inert-rewrite carve-out, each
        // beside its clean contrast "rewrite equal to done".
        // (a) The relation in a negative position: `\not(φ => done())` states that some element
        // of `φ` has no successor in `done()`, false of the all-to-all relation. It is not on the
        // spine, so no carve-out is asked: read whole, as before (unclean before too).
        ("rewrite under not", rewrite_under_not.clone()),
        // (b) A `\next` under `\not` anywhere in the text, here at `Away`, where it counts
        // nothing itself: the all-to-all relation no longer satisfies the theory, so every
        // relation of states is counted, the family's own `go(l(X, E)) => done()` among them.
        // Was clean: a wrong value by the ruling.
        (
            "negative next beside the rewrites",
            away_free(NOT_NEXT_AWAY, "away{}()"),
        ),
        // (c) A next state whose nonemptiness rests on a reading (kk:t397's
        // `functional-axiom` at `kf`): counted, the reading not taken. Was clean (the clean
        // check ran before `kf`'s one value was marked as resting on that reading, so it was
        // read as stated): a wrong value.
        (
            "rewrite equal to a functional-alone symbol",
            format!("{KF}{}", rewrite_equal(KF_TOP)),
        ),
        // OVLTOP-4 (Q-O6 (2)): `\floor(k())` asserts `k() = \top`, `Exp` one element. Was
        // clean: a wrong value.
        (
            "floor",
            format!("{K_ALONE}{}", ceil(r"\floor{SortExp{}, SortExp{}}(k{}())")),
        ),
        // OVLTOP-4 (Q-O6 (3)): an axiom asserts its pattern is the whole carrier, so the
        // top-level `\or(k(), done())` (written `constructor{}()`, which the load needs to read
        // an `\or` axiom) is the pair `\or(k(), done())`/`\top`. Unclean before too, as an
        // incomplete no-junk (OVLCLEAN-5): its generators leave out `c`, `go` and the members.
        (
            "or k done",
            format!(
                "{K_ALONE}  axiom{{}} \\or{{SortExp{{}}}}(k{{}}(), done{{}}()) [constructor{{}}()]\n"
            ),
        ),
        // OVLTOP-4 (Q-O6 (4)): the same no-junk with `l` listed at the fixed argument `c()`:
        // complete by its generators' names, but not kompile's shape, and it equates every
        // `l(I, E)` with `E` other than `c()` with some alternative's term. Was clean (every
        // `constructor{}()` axiom passed over): a wrong value.
        (
            "no-junk at a fixed argument",
            no_junk(r"\exists{SortExp{}}(X0:SortInt{}, l{}(X0:SortInt{}, c{}()))"),
        ),
        // OVLTOP-4 (KCore's ruling Q-O10): `kb() = W`, `W` at `Away`, makes `Away` one
        // element; `c2`, injective from `Exp` into `Away`, then makes `Exp` one element,
        // equating the members' terms, though no position of the sentence is at `Exp`. A sort
        // is member-reached through the one-way symbols into it.
        ("away variable side", away_argument("", "W:SortAway{}")),
        // OVLTOP-4b (a8's ruling 3): an injection `inj{Exp,Away}` written in a sentence (an
        // inert rewrite), though no subsort licenses it, is injective: `Away` one element makes
        // `Exp` one element. Was clean (injections were not followed): a wrong value.
        (
            "away variable side beside a written injection",
            away_free(INJ_REWRITE, "W:SortAway{}"),
        ),
        // OVLTOP-4 (KCore's ruling Q-O11): a symbol stops only where every sentence naming it
        // reads it at a pair's root (or is its own one-value sentence). `gc`'s ceil sentence
        // names it inside `\ceil`, so `gc` does not stop, and `kb() = gc(Y)` counts `Y` at
        // `Exp`. Was clean (`gc` stopped): a wrong value by the ruling.
        (
            "away named outside a root",
            away_free(&hu("[function{}()]"), "gc{}(Y:SortExp{})"),
        ),
        // Q-O11: `unit{}()` relates `hu`'s application to its argument, `hu(Y1, e) =
        // hu(Y2, e)` giving `Y1 = Y2`: `hu` does not stop, `gc(Y)` is walked, `Y` counts. Was
        // clean (`hu` stopped): a wrong value.
        (
            "away unit",
            away_free(&hu("[function{}(), unit{}(eu{}())]"), HU_GC_Y),
        ),
        // Q-O11: a mirrored equation `K = hu(K, eu())` gives `hu` the value `K`, which varies:
        // `hu` does not stop.
        (
            "away mirrored",
            away_free(
                &format!(
                    "{}{}",
                    hu("[function{}()]"),
                    r"  axiom{R} \implies{R}(\top{R}(), \equals{SortAway{}, R}(
      \ceil{SortAway{}, SortAway{}}(away{}()),
      \and{SortAway{}}(\equals{SortAway{}, SortAway{}}(K:SortAway{}, hu{}(K:SortAway{}, eu{}())), \top{SortAway{}}()))) []
"
                ),
                HU_GC_Y,
            ),
        ),
        // OVLTOP-4b (a8's ruling 2): `\rewrites(φ, \bottom)` and `\implies(φ, \next \bottom)`
        // state `¬φ`, and `φ` holds `l(X, E) = c()`: counted, as every sentence. Was clean (every
        // rewrite passed over): a wrong value by the ruling. Contrast: "rewrite equal to done".
        // (`\implies(φ, \next \bottom)` itself never loads: `NextNotEntailed`, its next state
        // not shown defined.)
        ("rewrite equal to bottom", rewrite_equal(BOTTOM)),
        // Ruling 2 on Q-O11: an occurrence of a stop candidate inside a rewrite that asserts
        // something, at no pair's root, strikes it. `fo(c()) => \bottom` names `fo` at no pair's
        // root, so `fo` does not stop, and `kb() = fo(Y)` counts `Y` at `Exp`. Contrast: "away
        // opaque argument named in an inert rewrite" (clean).
        (
            "away opaque argument named in a rewrite",
            away_free(
                &format!("{FO}{}", fo_rewrite(r"\bottom{SortAway{}}()")),
                FO_Y,
            ),
        ),
        // The depth-2 clean case's contrast: `hf` injective, the walk enters `cf(Y)` at `Far`,
        // which reaches `Exp` through `cf`.
        (
            "away argument depth 2 through a far sort",
            away_free(
                r"  sort SortFar{} []
  symbol cf{}(SortExp{}) : SortFar{} [constructor{}(), functional{}(), injective{}()]
  symbol hf{}(SortFar{}) : SortAway{} [function{}(), injective{}()]
",
                "hf{}(cf{}(Y:SortExp{}))",
            ),
        ),
    ];
    for (name, extra) in &clean {
        let (result, readings, opened) = matching(extra, ReadingMode::Default);
        // `fz`'s premise is exempt only because `tb()` (and `fb()`) is at most one element,
        // which rests on kk:t400's `one-value` at the constructor: the clean verdict is carried
        // with it and the default match records it (a8's ruling (ii) of 2026-12-05). Moved:
        // recorded no `one-value` before (cause OVLTOP-4d (b): `fz`, of at most one value by
        // `function{}()`, now asks at most one element of its right side).
        let expected: &[_] = if name.starts_with("requires clause beside an")
            || *name == "domain beside one value"
        {
            &[ONE_VALUE, FUNCTIONAL_AXIOM, OVERLOAD_EQUAL]
        } else {
            &[FUNCTIONAL_AXIOM, OVERLOAD_EQUAL]
        };
        assert!(
            matches!(result, MatchResult::Failed(_)) && readings == expected && opened.is_none(),
            "{name}: {result:?} {readings:?} {opened:?}"
        );
    }
    // OVLTOP-2: `f(c()) = go(c())` is a use (`f` an opaque function, one equation, a constructor
    // pattern on the left, no variable on the right), so neither side counts; `f(c()) = go(Z)`,
    // below, is none and counts. Its premise `X0 \in c()` is exempt (KCore's rule of 2026-12-05,
    // OVLTOP-4d) only because `go(c())` denotes exactly one element, which rests on kk:t400's
    // `one-value` at the constructors `go` and `c`: the clean verdict is carried with that
    // reading, and the default match that uses it records it (a8's ruling (ii) of 2026-12-05).
    // Moved: recorded no `one-value` before (cause: OVLTOP-4d, the premise read unless exempt).
    let (result, readings, opened) = matching(&unary("go{}(c{}())"), ReadingMode::Default);
    assert!(
        matches!(result, MatchResult::Failed(_))
            && readings == [ONE_VALUE, FUNCTIONAL_AXIOM, OVERLOAD_EQUAL]
            && opened.is_none(),
        "use: {result:?} {readings:?} {opened:?}"
    );
    // Strict, as every case below: left open at `functional-attribute-meaning`, asked first.
    let (result, readings, opened) = matching(&unary("go{}(c{}())"), ReadingMode::Strict);
    assert!(
        matches!(result, MatchResult::Indeterminate { .. })
            && readings.is_empty()
            && opened == Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into()),
        "use, Strict: {result:?} {readings:?} {opened:?}"
    );
    for (name, extra) in &unclean {
        let (result, readings, opened) = matching(extra, ReadingMode::Default);
        // Observed: with the executable equations of `k` whose right side holds a variable its
        // left side does not bind, the match is left open naming no point (the cause is not
        // pinned here), and so with `fz`'s two executable equations of one number (observed,
        // OVLTOP-4d); with the non-executable ones, the variable side among them, it names the
        // overload row.
        let executable = matches!(
            *name,
            "variable"
                | "executable or"
                | "requires clause beside an overlapping equation of its number"
        );
        assert!(
            matches!(result, MatchResult::Indeterminate { .. })
                && readings == [FUNCTIONAL_AXIOM]
                && opened == (!executable).then(|| OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS.into()),
            "{name}: {readings:?} {opened:?}"
        );
    }
    for (name, extra) in clean.iter().chain(&unclean) {
        let (result, readings, opened) = matching(extra, ReadingMode::Strict);
        assert!(
            matches!(result, MatchResult::Indeterminate { .. })
                && readings.is_empty()
                && opened == Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into()),
            "{name}, Strict: {result:?} {readings:?} {opened:?}"
        );
    }

    let bare = load("  axiom{R} \\equals{SortExp{}, R}(c{}(), \\top{SortExp{}}()) []\n");
    assert!(
        matches!(
            bare,
            Err(DefinitionError::Axiom(AxiomError::TheorySentence(_)))
        ),
        "{:?}",
        bare.err()
    );
    for (name, extra) in [
        ("executable top", equation(TOP, "")),
        ("executable not bottom", equation(NOT_BOTTOM, "")),
        (
            "overload top",
            r"  axiom{R} \equals{SortExp{}, R}(
      q{}(inj{SortInt{}, SortExp{}}(X:SortInt{}), Y:SortExp{}), \top{SortExp{}}())
      [symbol-overload{}(q{}(), l{}())]
"
            .to_owned(),
        ),
    ] {
        let refused = load(&extra);
        assert!(
            matches!(
                refused,
                Err(DefinitionError::RulePattern(
                    RulePatternError::TopFunctionEquation { .. }
                ))
            ),
            "{name}: {:?}",
            refused.err()
        );
    }
}

/// [`overload_family_text`]'s family without `m` (not closed under meets), with a fourth
/// production, the constructor `p(Exp, Exp)`, that overloads `r`. The axioms of `q` over `l` and
/// over `r` write their overload equations as kompile writes them; that of `p` over `r` writes
/// the step at the one argument `one()` alone, so the pair `(p, r)` is named by the attribute
/// only (kk:t197-overload-ctor), a step the text does not write. `l`, `r` and `p` are
/// constructors, so every subject below is a value whose root is fixed and no equation of an
/// `anywhere` root is in question; only the overload steps are. The family is still not closed
/// under meets: `l` and `r` share the lower bound `(Int, Int)` with no production there.
fn per_step_overload_text() -> BackendDefinition {
    load_members_unstated(
        r#"
  sort SortInt{} []
  sort SortExp{} []
  symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
  symbol one{}() : SortInt{} [constructor{}(), functional{}()]
  symbol c{}() : SortExp{} [constructor{}(), functional{}()]
  symbol done{}() : SortExp{} [constructor{}(), functional{}()]
  symbol go{}(SortExp{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  symbol q{}(SortExp{}, SortExp{}) : SortExp{} [anywhere{}(), functional{}(), injective{}()]
  symbol l{}(SortInt{}, SortExp{}) : SortExp{} [constructor{}(), functional{}()]
  symbol r{}(SortExp{}, SortInt{}) : SortExp{} [constructor{}(), functional{}()]
  symbol p{}(SortExp{}, SortExp{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(Val:SortExp{},
      \equals{SortExp{}, R}(Val:SortExp{}, inj{SortInt{}, SortExp{}}(From:SortInt{})))
      [subsort{SortInt{}, SortExp{}}()]
  axiom{R} \equals{SortExp{}, R}(
      q{}(inj{SortInt{}, SortExp{}}(X:SortInt{}), Y:SortExp{}),
      l{}(X:SortInt{}, Y:SortExp{})
  ) [symbol-overload{}(q{}(), l{}())]
  axiom{R} \equals{SortExp{}, R}(
      q{}(X:SortExp{}, inj{SortInt{}, SortExp{}}(Y:SortInt{})),
      r{}(X:SortExp{}, Y:SortInt{})
  ) [symbol-overload{}(q{}(), r{}())]
  axiom{R} \equals{SortExp{}, R}(
      p{}(X:SortExp{}, inj{SortInt{}, SortExp{}}(one{}())),
      r{}(X:SortExp{}, one{}())
  ) [symbol-overload{}(p{}(), r{}())]
  axiom{} \rewrites{SortExp{}}(
      \and{SortExp{}}(go{}(l{}(X:SortInt{}, E:SortExp{})), \top{SortExp{}}()),
      \and{SortExp{}}(done{}(), \top{SortExp{}}())
  ) [label{}("lift")]
"#,
    )
}

/// What a match of `pattern` against `subject` over `definition` in a scope of `mode` gives: the
/// result's kind, the readings the scope took, and the point it opened.
fn observe_match(
    definition: &BackendDefinition,
    mode: ReadingMode,
    pattern: &str,
    subject: &str,
) -> (&'static str, Vec<ParameterReading>, Option<OpenPoints>) {
    let pattern = internal_term(definition, pattern);
    let subject = internal_term(definition, subject);
    let scope = ReadingScope::enter(mode);
    let result = match_terms_in_definition(MatchMode::Rewrite, definition, &pattern, &subject);
    let kind = match result {
        MatchResult::Success(_) => "success",
        MatchResult::Failed(_) => "failed",
        MatchResult::Indeterminate { .. } => "indeterminate",
        MatchResult::Undecided(_) => "undecided",
    };
    (kind, scope.readings(), scope.opened())
}

/// overload-uncovered-arguments and overload-covered-arguments per step (k-rust-a8's rulings Q43c
/// and Q48 of 2026-12-04), in a family not closed under meets ([`per_step_overload_text`]), whose
/// steps `(q, l)` and `(q, r)` are written and `(p, r)` is not. Each case is matched in both
/// modes.
///
/// - Lift, written: `go(l(X, E))` at `go(r(c(), one()))`. `l` and `r` lift to `q` through
///   `(q, l)` and `(q, r)`, so `l(X, E)` is `q(inj(X), E)` and `r(c(), one())` is
///   `q(c(), inj(one()))` by sentences of the text; decomposing `q` rests on `q`'s injectivity,
///   which no written sentence states (no form F3 of `q`; the written steps are equations, which
///   state none), so it is kk:t407-overload-uncovered's: the family is not closed under meets,
///   its policy gives no reading, and the match is left open at overload-uncovered-arguments in
///   both modes. Re-recorded (k-rust-a8's ruling of 2026-12-04, OVLCLEAN-3): it failed reading
///   nothing while the written steps were taken to decide the decomposition.
/// - Lift matched, written (Q48 (b)): at `go(r(inj(one()), one()))` the lift matches, each side
///   an instance of its written sentence at arguments in the lesser's sorts: no
///   overload-covered-arguments reading is taken. (A written sentence quantifies over exactly
///   the lesser's argument sorts, `written_overload_equation`, so a lift at arguments outside it
///   does not arise.)
/// - Decomposition per step (Q48 (a)): `go(l(X, c()))` at `go(l(one(), done()))` decomposes `l`,
///   whose injectivity the text writes (form F3, as for every constructor here), though its
///   family has an attribute-only step: it fails reading nothing.
/// - Separation, whole family (Q48 (a)): `go(inj(one()))` at `go(l(one(), c()))` separates
///   `l`'s class from an injection's (kk:t407-overload-uncovered (5)). `l`'s own step `(q, l)` is
///   written, but its class reaches through `q` the terms of `r` and through them those of `p` by
///   the attribute-only `(p, r)`: the match names overload-uncovered-arguments in both modes (the
///   policy of a family not closed under meets, `overload-equal-covered-only`, gives no reading),
///   taking no overload-equal. The same pair in [`overload_family_text`] without `m`, every step
///   of which is written, names the same point (k-rust-a8's ruling Q57 of 2026-12-04,
///   re-expected from a refutation reading nothing): written steps are equations, which state no
///   apartness, so they change which terms the separation compares, never whether it needs the
///   reading. (The injection replaces OVERREC-8's `go(c())` on OVERREC-9: the texts write the
///   no-confusion of `l` and the outside constructor `c`, which decides that pair by itself,
///   recording nothing, as `an_overload_familys_separation_follows_its_text` pins; no sentence
///   names an injection, so the pair stays t407's.)
///
/// (Not pinned here: a decomposition or lift through `p`, the greater of the attribute-only
/// step. Its own sentence `p(X, inj(one())) = r(X, one())` is an equation at the root of a
/// constructor, which leaves `p`'s applications uninterpreted whatever the overload rows say.)
#[test]
fn a_written_step_decomposes_reading_nothing_and_no_step_separates_without_the_row() {
    const INJECTION: &str = "go{}(inj{SortInt{}, SortExp{}}(one{}()))";
    let text = per_step_overload_text();
    let written = overload_family_text(false);
    let uncovered = || Some(OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS.into());
    let covered = || Some(OpenPoint::OVERLOAD_COVERED_ARGUMENTS.into());
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let observations = [
            (
                &text,
                "go{}(l{}(X:SortInt{}, E:SortExp{}))",
                "go{}(r{}(c{}(), one{}()))",
            ),
            (
                &text,
                "go{}(l{}(X:SortInt{}, E:SortExp{}))",
                "go{}(r{}(inj{SortInt{}, SortExp{}}(one{}()), one{}()))",
            ),
            (
                &text,
                "go{}(l{}(X:SortInt{}, c{}()))",
                "go{}(l{}(one{}(), done{}()))",
            ),
            (&text, INJECTION, "go{}(l{}(one{}(), c{}()))"),
            (&written, INJECTION, "go{}(l{}(one{}(), c{}()))"),
        ]
        .map(|(definition, pattern, subject)| observe_match(definition, mode, pattern, subject));
        let message = format!("{mode:?}: {observations:#?}");
        let [
            lift_refuted,
            lift_matched,
            written_decomposition,
            separation,
            written_separation,
        ] = &observations;
        let reads_no_overload_row =
            |(kind, readings, opened): &(&str, Vec<ParameterReading>, Option<OpenPoints>),
             expected: &str| {
                *kind == expected
                    && !readings.contains(&OVERLOAD_EQUAL)
                    && !readings.contains(&COVERED_OVERLOAD_EQUAL)
                    && *opened != uncovered()
                    && *opened != covered()
            };
        assert!(
            lift_refuted.0 == "indeterminate"
                && !lift_refuted.1.contains(&OVERLOAD_EQUAL)
                && lift_refuted.2 == uncovered(),
            "{message}"
        );
        assert!(reads_no_overload_row(lift_matched, "success"), "{message}");
        assert!(
            reads_no_overload_row(written_decomposition, "failed"),
            "{message}"
        );
        for separation in [separation, written_separation] {
            assert!(
                separation.0 == "indeterminate"
                    && !separation.1.contains(&OVERLOAD_EQUAL)
                    && separation.2 == uncovered(),
                "{message}"
            );
        }
    }
}

/// [`overload_family_text`] closed under meets, with a second overload family: the constructor
/// `hc : SortC` overloading the constructors `fa : SortA` and `gb : SortB`, with `SortA < SortC`
/// and `SortB < SortC`. Without `closed` all three take one `SortExp` argument, and the family
/// has no production at the meet of `fa` and `gb` (not closed under meets). With it they take
/// two: `hc(Exp, Top)`, `fa(Exp, Int)` and `gb(Exp, Key)`, with `SortInt < SortTop` and
/// `SortKey < SortTop`; `fa` and `gb` share no lower bound at their second argument, so the
/// family is closed under meets. With `shared` the sort `SortD` is below both `SortA` and
/// `SortB` (and `SortC`); without it `SortA` and `SortB` have no common lower sort.
fn sort_apart_overload_text(shared: bool, closed: bool) -> BackendDefinition {
    let mut extra = String::from(
        r#"
  sort SortA{} []
  sort SortB{} []
  sort SortC{} []
  axiom{R} \exists{R}(V:SortC{}, \equals{SortC{}, R}(V:SortC{}, inj{SortA{}, SortC{}}(F:SortA{})))
      [subsort{SortA{}, SortC{}}()]
  axiom{R} \exists{R}(V:SortC{}, \equals{SortC{}, R}(V:SortC{}, inj{SortB{}, SortC{}}(F:SortB{})))
      [subsort{SortB{}, SortC{}}()]
"#,
    );
    extra.push_str(if closed {
        r#"
  sort SortKey{} []
  sort SortTop{} []
  symbol key{}() : SortKey{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(V:SortTop{}, \equals{SortTop{}, R}(V:SortTop{}, inj{SortInt{}, SortTop{}}(F:SortInt{})))
      [subsort{SortInt{}, SortTop{}}()]
  axiom{R} \exists{R}(V:SortTop{}, \equals{SortTop{}, R}(V:SortTop{}, inj{SortKey{}, SortTop{}}(F:SortKey{})))
      [subsort{SortKey{}, SortTop{}}()]
  symbol hc{}(SortExp{}, SortTop{}) : SortC{} [constructor{}(), functional{}(), injective{}()]
  symbol fa{}(SortExp{}, SortInt{}) : SortA{} [constructor{}(), functional{}(), injective{}()]
  symbol gb{}(SortExp{}, SortKey{}) : SortB{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \equals{SortC{}, R}(
      hc{}(X:SortExp{}, inj{SortInt{}, SortTop{}}(Y:SortInt{})),
      inj{SortA{}, SortC{}}(fa{}(X:SortExp{}, Y:SortInt{}))
  ) [symbol-overload{}(hc{}(), fa{}())]
  axiom{R} \equals{SortC{}, R}(
      hc{}(X:SortExp{}, inj{SortKey{}, SortTop{}}(Y:SortKey{})),
      inj{SortB{}, SortC{}}(gb{}(X:SortExp{}, Y:SortKey{}))
  ) [symbol-overload{}(hc{}(), gb{}())]
"#
    } else {
        r#"
  symbol hc{}(SortExp{}) : SortC{} [constructor{}(), functional{}(), injective{}()]
  symbol fa{}(SortExp{}) : SortA{} [constructor{}(), functional{}(), injective{}()]
  symbol gb{}(SortExp{}) : SortB{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \equals{SortC{}, R}(hc{}(X:SortExp{}), inj{SortA{}, SortC{}}(fa{}(X:SortExp{})))
      [symbol-overload{}(hc{}(), fa{}())]
  axiom{R} \equals{SortC{}, R}(hc{}(X:SortExp{}), inj{SortB{}, SortC{}}(gb{}(X:SortExp{})))
      [symbol-overload{}(hc{}(), gb{}())]
"#
    });
    if shared {
        extra.push_str(
            r#"
  sort SortD{} []
  axiom{R} \exists{R}(V:SortA{}, \equals{SortA{}, R}(V:SortA{}, inj{SortD{}, SortA{}}(F:SortD{})))
      [subsort{SortD{}, SortA{}}()]
  axiom{R} \exists{R}(V:SortB{}, \equals{SortB{}, R}(V:SortB{}, inj{SortD{}, SortB{}}(F:SortD{})))
      [subsort{SortD{}, SortB{}}()]
  axiom{R} \exists{R}(V:SortC{}, \equals{SortC{}, R}(V:SortC{}, inj{SortD{}, SortC{}}(F:SortD{})))
      [subsort{SortD{}, SortC{}}()]
"#,
        );
    }
    overload_family_text_with(true, &extra)
}

/// Two injections into `SortC` from `SortA` and `SortB`, which share no lower sort, are apart
/// by kk:t401-inj-ctor-distinct (2) (settled; its [ruling.kore] (6)): no element is in both,
/// whatever their operands, so the match refutes them by their sorts before the overload lift
/// to `hc` is matched, taking no reading and opening no point in either scope
/// ([`sort_apart_overload_text`]):
///
/// - on the family closed under meets, `inj{A, C}(fa(l(X, E), I))` against
///   `inj{B, C}(gb(r(c(), one()), key()))`, whose lift's first arguments are a pair of the
///   meet-closed family `q`;
/// - on the family not closed under meets, `inj{A, C}(fa(X))` against `inj{B, C}(gb(c()))`.
///
/// Neither lift refutes its pair (the lifted `hc` applications are left undecided), so before
/// the sorts were tested ahead of the lift neither pair was refuted. The cause is the sorts:
/// with `SortD` below both `SortA` and `SortB` the injections may share an element and the same
/// pairs go to the lift, where they are no longer refuted by their sorts: the closed family's
/// pair by its lifts' written one way and their arguments' sorts instead, the other undecided.
#[test]
fn injections_apart_by_sorts_refute_an_overload_pair_before_its_lift_is_matched() {
    const NESTED: (&str, &str) = (
        "inj{SortA{}, SortC{}}(fa{}(l{}(X:SortInt{}, E:SortExp{}), I:SortInt{}))",
        "inj{SortB{}, SortC{}}(gb{}(r{}(c{}(), one{}()), key{}()))",
    );
    const LIFT_MATCHES: (&str, &str) = (
        "inj{SortA{}, SortC{}}(fa{}(X:SortExp{}))",
        "inj{SortB{}, SortC{}}(gb{}(c{}()))",
    );
    let matching = |definition: &BackendDefinition, (pattern, subject): (&str, &str), mode| {
        let scope = ReadingScope::enter(mode);
        let result = match_terms_in_definition(
            MatchMode::Rewrite,
            definition,
            &internal_term(definition, pattern),
            &internal_term(definition, subject),
        );
        (result, scope.readings(), scope.opened())
    };
    for (closed, pair) in [(true, NESTED), (false, LIFT_MATCHES)] {
        let apart = sort_apart_overload_text(false, closed);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (result, readings, opened) = matching(&apart, pair, mode);
            assert!(
                matches!(result, MatchResult::Failed(FailReason::DifferentSorts(..)))
                    && readings.is_empty()
                    && opened.is_none(),
                "{pair:?} {mode:?}: {result:?} {readings:?} {opened:?}"
            );
        }
    }

    for (closed, pair) in [(true, NESTED), (false, LIFT_MATCHES)] {
        let shared = sort_apart_overload_text(true, closed);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (result, readings, opened) = matching(&shared, pair, mode);
            let message = format!("shared {pair:?} {mode:?}: {result:?} {readings:?} {opened:?}");
            assert!(
                !matches!(result, MatchResult::Failed(FailReason::DifferentSorts(..))),
                "{message}"
            );
            // Over the first text each side is lifted through a written overload axiom to an
            // application of `hc`, whose one way the text writes (form F3), and the lifts' second
            // arguments `inj{Int, Top}(I)` and `inj{Key, Top}(key())` are apart by
            // kk:t401-inj-ctor-distinct (2), `Int` and `Key` sharing no lower sort: the pair is
            // refuted through written sentences and a settled convention alone, nothing recorded
            // in either scope (k-rust-a8's ruling Q-O2 of 2026-12-04; re-recorded from
            // kk:t407-overload-uncovered's `overload-equal`, which the answer no longer
            // consumes; t407's separation of two least members where the general's one way is
            // unwritten is pinned by `an_overload_familys_separation_follows_its_text`). Over the
            // second the lifts `hc(X)` and `hc(c())` have no argument pair apart, the family is
            // not closed under meets, and the pair is undecided at the point.
            if closed {
                assert!(
                    matches!(
                        result,
                        MatchResult::Failed(FailReason::DifferentSymbols(..))
                    ) && readings.is_empty()
                        && opened.is_none(),
                    "{message}"
                );
            } else {
                assert!(
                    matches!(result, MatchResult::Indeterminate { .. })
                        && readings.is_empty()
                        && opened == Some(OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS.into()),
                    "{message}"
                );
            }
        }
    }

    // A family kk:t407-overload-uncovered does not rule (its greater production `hc` declared
    // `function{}()`): the sort test is kk:t401-inj-ctor-distinct (2)'s, whatever the family, so
    // the same pair is refuted by its sorts there too, reading nothing; with `SortD` below both
    // sources it is not refuted by them.
    for shared in [false, true] {
        let unruled = sort_apart_unruled_text(shared);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (result, readings, opened) = matching(&unruled, LIFT_MATCHES, mode);
            let by_sorts = matches!(result, MatchResult::Failed(FailReason::DifferentSorts(..)));
            assert!(
                by_sorts != shared && (shared || readings.is_empty() && opened.is_none()),
                "unruled shared={shared} {mode:?}: {result:?} {readings:?} {opened:?}"
            );
        }
    }
}

/// [`sort_apart_overload_text`]'s family not closed under meets, with `hc` declared
/// `function{}()`: a family with a function production, which kk:t407-overload-uncovered does
/// not rule (`FamilyClosure::Unruled`). With `shared`, `SortD` is below `SortA`, `SortB` and
/// `SortC`.
fn sort_apart_unruled_text(shared: bool) -> BackendDefinition {
    let mut extra = String::from(
        r#"
  sort SortA{} []
  sort SortB{} []
  sort SortC{} []
  axiom{R} \exists{R}(V:SortC{}, \equals{SortC{}, R}(V:SortC{}, inj{SortA{}, SortC{}}(F:SortA{})))
      [subsort{SortA{}, SortC{}}()]
  axiom{R} \exists{R}(V:SortC{}, \equals{SortC{}, R}(V:SortC{}, inj{SortB{}, SortC{}}(F:SortB{})))
      [subsort{SortB{}, SortC{}}()]
  symbol hc{}(SortExp{}) : SortC{} [function{}(), functional{}()]
  symbol fa{}(SortExp{}) : SortA{} [constructor{}(), functional{}(), injective{}()]
  symbol gb{}(SortExp{}) : SortB{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \equals{SortC{}, R}(hc{}(X:SortExp{}), inj{SortA{}, SortC{}}(fa{}(X:SortExp{})))
      [symbol-overload{}(hc{}(), fa{}())]
  axiom{R} \equals{SortC{}, R}(hc{}(X:SortExp{}), inj{SortB{}, SortC{}}(gb{}(X:SortExp{})))
      [symbol-overload{}(hc{}(), gb{}())]
"#,
    );
    if shared {
        extra.push_str(
            r#"
  sort SortD{} []
  axiom{R} \exists{R}(V:SortA{}, \equals{SortA{}, R}(V:SortA{}, inj{SortD{}, SortA{}}(F:SortD{})))
      [subsort{SortD{}, SortA{}}()]
  axiom{R} \exists{R}(V:SortB{}, \equals{SortB{}, R}(V:SortB{}, inj{SortD{}, SortB{}}(F:SortD{})))
      [subsort{SortD{}, SortB{}}()]
  axiom{R} \exists{R}(V:SortC{}, \equals{SortC{}, R}(V:SortC{}, inj{SortD{}, SortC{}}(F:SortD{})))
      [subsort{SortD{}, SortC{}}()]
"#,
        );
    }
    overload_family_text_with(true, &extra)
}

/// [`overload_family_text`] closed under meets, with the constructor `two` of `SortInt` and the
/// production `wrap(Int)`, which carries neither `function{}()` nor `constructor{}()` and heads
/// the equation `wrap(two()) = wrap(one())` carrying the axiom attribute `anywhere{}()`, with no
/// requires clause and its sides built from symbols with no overload attribute: the production
/// kk:t818-kore-anywhere-apart speaks of (its (7)). `wrap` states its one value by the sentence
/// kompile writes for a `functional` production, so nothing here reads kk:t397.
fn overload_family_with_anywhere_production() -> BackendDefinition {
    overload_family_text_with(
        true,
        r#"
  symbol two{}() : SortInt{} [constructor{}(), functional{}()]
  symbol wrap{}(SortInt{}) : SortInt{} [anywhere{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(V:SortInt{}, \equals{SortInt{}, R}(V:SortInt{}, wrap{}(X:SortInt{}))) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, two{}()), \top{R}())),
      \equals{SortInt{}, R}(wrap{}(X0:SortInt{}), \and{SortInt{}}(wrap{}(one{}()), \top{SortInt{}}()))
  ) [label{}("collapse"), anywhere{}()]
"#,
    )
}

/// A free constructor against an anywhere production's normal form below a decomposition of an
/// overloaded production: the pattern `m(two(), Y)` against `m(wrap(one()), one())`. `m` is a
/// production of a family closed under meets, so the two `m` applications share an element only
/// at equal arguments by its injectivity at uncovered arguments (kk:t407-overload-uncovered,
/// overload-uncovered-arguments' `overload-equal`). Below it, `two()` against `wrap(one())`, which
/// no equation rewrites (`two()` and `one()` are apart by a written sentence), is apart under
/// kk:t818-kore-anywhere-apart's `congruence-apart`: the congruence its equation generates relates
/// `wrap(one())` to `wrap(two())` and to nothing headed by a constructor. Both rows are decided,
/// so a default scope refutes the match and records both readings, without handing it to a
/// solver; a strict scope stops at the first it asks, the family's, and does not refute; with no
/// scope nothing is read and nothing refuted. Contrast: the pair alone, with no decomposition
/// above it, is refuted under `congruence-apart` alone and reads nothing of the family's row.
#[test]
fn an_anywhere_production_clash_below_an_overloaded_decomposition_is_refuted_by_both_rows() {
    let definition = overload_family_with_anywhere_production();
    let matching = |pattern: &str, subject: &str| {
        match_terms_in_definition(
            MatchMode::Rewrite,
            &definition,
            &internal_term(&definition, pattern),
            &internal_term(&definition, subject),
        )
    };
    let nested = || matching("m{}(two{}(), Y:SortInt{})", "m{}(wrap{}(one{}()), one{}())");
    let alone = || matching("two{}()", "wrap{}(one{}())");

    // The pair alone: left open on kk:t818's row outside a scope, refuted by a default scope
    // under `congruence-apart` alone.
    let open = alone();
    assert!(crate::support::open_on_anywhere_row(&open), "{open:?}");
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let refuted = alone();
        assert!(matches!(refuted, MatchResult::Failed(_)), "{refuted:?}");
        assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
    }

    // Below the decomposition the refutation rests on both rows: a default scope takes both.
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let refuted = nested();
        assert!(matches!(refuted, MatchResult::Failed(_)), "{refuted:?}");
        // Re-recorded (OVERREC-4C, k-rust-a8's ruling Q48 (a) of 2026-12-04): `m` is the
        // greater of no step, so its decomposition crosses none and reads no family row; the
        // refutation rests on `congruence-apart` alone.
        assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
    }
    // A strict scope stops at kk:t818's row, taking nothing, and refutes nothing (moved from the
    // family's row, which the decomposition of `m` no longer asks).
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let result = nested();
        assert!(crate::support::open_on_anywhere_row(&result), "{result:?}");
        assert_eq!(
            (scope.readings(), scope.opened()),
            (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into()))
        );
    }
    // With no scope nothing is read, so nothing is refuted: left open on kk:t818's row, as the
    // pair alone is (re-recorded with the strict scope's stop).
    let unscoped = nested();
    assert!(
        crate::support::open_on_anywhere_row(&unscoped),
        "{unscoped:?}"
    );
}

/// [`overload_family_text`] closed under meets, with the constructor `two` of `SortInt` and the
/// production `wrap(Exp)` of `SortInt`, which carries neither `function{}()` nor
/// `constructor{}()` and heads the equation `wrap(done()) = wrap(argument)` carrying the axiom
/// attribute `anywhere{}()`, with no requires clause. Both sides are rooted at `wrap`, whatever
/// `argument` is, so the class of roots its anywhere equation relates `wrap`'s terms to is
/// `wrap` alone (k-rust-a8's ruling of 2026-12-02 on kk:t818-kore-anywhere-apart (7)).
fn overload_family_with_anywhere_equation_to(argument: &str) -> BackendDefinition {
    overload_family_text_with(
        true,
        &format!(
            r#"
  symbol two{{}}() : SortInt{{}} [constructor{{}}(), functional{{}}()]
  symbol wrap{{}}(SortExp{{}}) : SortInt{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}}(V:SortInt{{}}, \equals{{SortInt{{}}, R}}(V:SortInt{{}}, wrap{{}}(X:SortExp{{}}))) []
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, done{{}}()), \top{{R}}())),
      \equals{{SortInt{{}}, R}}(wrap{{}}(X0:SortExp{{}}), \and{{SortInt{{}}}}(wrap{{}}({argument}), \top{{SortInt{{}}}}()))
  ) [label{{}}("collapse"), anywhere{{}}()]
"#
        ),
    )
}

/// kk:t818-kore-anywhere-apart's row decides an anywhere production against a constructor its
/// anywhere equations do not relate it to. The pattern `m(two(), Y)` against
/// `m(wrap(c()), one())`, below a decomposition of the overloaded `m`
/// (kk:t407-overload-uncovered), and the pair `two()` against `wrap(c())` alone, on two texts
/// that differ only in the right side of `wrap`'s anywhere equation
/// ([`overload_family_with_anywhere_equation_to`]).
///
/// Inside (7)'s words (`wrap(done()) = wrap(c())`, every symbol of the sides free of the
/// attributes it names), and with `m`, named by an overload attribute, below the right side's
/// root (`wrap(done()) = wrap(m(one(), one()))`): the equation relates `wrap` terms to `wrap`
/// terms alone, a class `two` is outside of, so by k-rust-a8's ruling of 2026-12-02 (scope by
/// root-head closures) the row decides the pair whatever `m` computes below the root. A default
/// scope refutes, recording `congruence-apart` and, below the decomposition, the family's
/// `overload-equal`; a strict scope stops at the family's row. The texts whose class meets the
/// constructor's or has no bound, where the pair stays unstated, are
/// [`anywhere_root_classes_decide_the_scope_of_kk_t818_against_a_constructor`]'s.
#[test]
fn an_anywhere_production_clash_reads_kk_t818_only_within_its_stated_scope() {
    for argument in ["c{}()", "m{}(one{}(), one{}())"] {
        let definition = overload_family_with_anywhere_equation_to(argument);
        let matching = |pattern: &str, subject: &str| {
            match_terms_in_definition(
                MatchMode::Rewrite,
                &definition,
                &internal_term(&definition, pattern),
                &internal_term(&definition, subject),
            )
        };
        let nested = || matching("m{}(two{}(), Y:SortInt{})", "m{}(wrap{}(c{}()), one{}())");
        let alone = || matching("two{}()", "wrap{}(c{}())");

        let open = alone();
        assert!(
            crate::support::open_on_anywhere_row(&open),
            "{argument}: {open:?}"
        );
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let refuted = alone();
            assert!(
                matches!(refuted, MatchResult::Failed(_)),
                "{argument}: {refuted:?}"
            );
            assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let refuted = nested();
            assert!(
                matches!(refuted, MatchResult::Failed(_)),
                "{argument}: {refuted:?}"
            );
            // Re-recorded (OVERREC-4C, Q48 (a)): the decomposition of `m`, the greater of no
            // step, reads no family row.
            assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let result = nested();
            assert!(
                crate::support::open_on_anywhere_row(&result),
                "{argument}: {result:?}"
            );
            assert_eq!(
                (scope.readings(), scope.opened()),
                (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into()))
            );
        }
    }
}

/// [`overload_family_text`] closed under meets, with the hooked sort `SortNum`, the function
/// `plus(Num, Num)`, the function `fexp(Num)` of `SortExp`, the constructors `look(Num)` and
/// `arr(Num)` of `SortExp`, the production `get(Exp, Num)` of `SortExp`, which carries neither
/// `function{}()` nor `constructor{}()` and heads the anywhere equation
/// `get(arr(L), N) = right` (SIMPLE's `array(L, _)[N] => lookup(L +Int N)` in miniature), and
/// the production `g(Num)` of `SortExp`, which heads the anywhere equations `g(0) = look(0)` and
/// `g(1) = go(c())`. `get`'s equation has the requires clause `requires` (`\top` for none), the
/// others none. The texts differ only in `right` and `requires`.
fn anywhere_root_classes_text(right: &str, requires: &str) -> BackendDefinition {
    anywhere_root_classes_text_with(right, requires, "")
}

/// [`anywhere_root_classes_text`] with the sentences `extra` added.
fn anywhere_root_classes_text_with(right: &str, requires: &str, extra: &str) -> BackendDefinition {
    overload_family_text_with(
        true,
        &format!(
            r#"
  hooked-sort SortNum{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  hooked-symbol gtNum{{}}(SortNum{{}}, SortNum{{}}) : SortBool{{}} [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
  symbol plus{{}}(SortNum{{}}, SortNum{{}}) : SortNum{{}} [function{{}}(), functional{{}}()]
  symbol fexp{{}}(SortNum{{}}) : SortExp{{}} [function{{}}(), functional{{}}()]
  symbol look{{}}(SortNum{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol arr{{}}(SortNum{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol get{{}}(SortExp{{}}, SortNum{{}}) : SortExp{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  symbol g{{}}(SortNum{{}}) : SortExp{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, get{{}}(X:SortExp{{}}, Y:SortNum{{}}))) []
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, g{{}}(X:SortNum{{}}))) []
  axiom{{R}} \implies{{R}}(
      \and{{R}}({requires}, \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, arr{{}}(L:SortNum{{}})), \and{{R}}(\in{{SortNum{{}}, R}}(X1:SortNum{{}}, N:SortNum{{}}), \top{{R}}()))),
      \equals{{SortExp{{}}, R}}(get{{}}(X0:SortExp{{}}, X1:SortNum{{}}), \and{{SortExp{{}}}}({right}, \top{{SortExp{{}}}}()))
  ) [label{{}}("array-lookup"), anywhere{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortNum{{}}, R}}(X0:SortNum{{}}, \dv{{SortNum{{}}}}("0")), \top{{R}}())),
      \equals{{SortExp{{}}, R}}(g{{}}(X0:SortNum{{}}), \and{{SortExp{{}}}}(look{{}}(\dv{{SortNum{{}}}}("0")), \top{{SortExp{{}}}}()))
  ) [label{{}}("g-look"), anywhere{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortNum{{}}, R}}(X0:SortNum{{}}, \dv{{SortNum{{}}}}("1")), \top{{R}}())),
      \equals{{SortExp{{}}, R}}(g{{}}(X0:SortNum{{}}), \and{{SortExp{{}}}}(go{{}}(c{{}}()), \top{{SortExp{{}}}}()))
  ) [label{{}}("g-go"), anywhere{{}}()]
{extra}"#
        ),
    )
}

/// k-rust-a8's ruling of 2026-12-02 on kk:t818-kore-anywhere-apart (7), scope by root-head
/// closures, on [`anywhere_root_classes_text`]: the normal form `get(done(), 5)` (no equation
/// applies: `done()` is no `arr` term) against free constructors.
///
/// - `get(arr(L), N) = look(plus(L, N))`, a function below the right side's root: `get`'s class
///   of side roots is `get`, `look`, `g` and `go` (`g` relates `look` to `go`), every side
///   bounding it. Against `done()`, outside the class, the row decides the pair as within (7):
///   open on its point with no scope, refuted under `congruence-apart` in a default scope, the
///   point opened and nothing refuted in a strict one. Against `look(X)`, the right side's own
///   root, and `go(X)`, in the class through `g`, the classes meet, and the pair is decided one
///   level below the roots (k-rust-a8's ruling of 2026-12-03, congruence-apart-one-level): the
///   subject's one root form is `(get, {done}, ..)`, which the side `get(arr(L), N)` does not
///   admit (`done` is no `arr`), and the constructors' forms, closed under the equations' sides,
///   are `(look, ..)`, `(get, {arr}, ..)`, `(g, ..)` and `(go, {c}, ..)`, apart from it at
///   `get`'s first argument. So both are decided as `done()` is. The contrast: against the
///   subject `get(arr(L), N)`, which the equation's left side admits, the forms meet, and
///   nothing refutes `look(X)` in any mode: the pair is left to the equation
///   ([`left_to_the_equation`]), with no reading recorded and no point opened.
/// - `get(arr(L), N) = fexp(plus(L, N))`, a function at the right side's root: its terms may be
///   any term of the sort, so the class has no bound, and `done()` is unstated as well, and so
///   is `look(X)`: the unbounded side may step from any form to any, so no forms are apart.
/// - Each of the two under the requires clause `N >Int 0` (a8 2026-12-02 Q2): the clause narrows
///   the instances the equation relates, never its sides' roots, so the classes are the same
///   and so is every verdict: `look` bounds the class and the row decides `done()`, `fexp`
///   leaves it without bound and `done()` is unstated. Before Q2 a requires clause left the
///   class without bound.
///
/// The overloaded constructor `m` against the normal form is unstated on every text, as within
/// (7) (the rows of `m`'s family do not reach `get`). And the same-root pair `look(3)` against
/// `look(plus(1, 2))` never reaches the row: it decomposes at the free constructor `look`, and
/// `3` against the unevaluated `plus(1, 2)` is left as the match's one remainder, the
/// function's value being no anywhere equation's.
///
/// `look(X)` against `get(done(), 5)` is the leaf of SIMPLE's array programs in miniature
/// (simple.md's `lvalue(lookup(L:Int) => loc(L))` tried at `lvalue(a[i])`, `a` and `i` still
/// identifiers): the classes meet, and it is decided one level below them; the miniature with
/// SIMPLE's injections is [`anywhere_forms_decide_simples_array_access_against_lookup`].
#[test]
fn anywhere_root_classes_decide_the_scope_of_kk_t818_against_a_constructor() {
    use k_rust_backend::matching::{MissingFact, UndecidedReason};
    use k_rust_backend::term::head::UnvaluedHead;
    let unstated = |result: &MatchResult, head_name: &str, constructor_name: &str| {
        matches!(
            result,
            MatchResult::Undecided(UndecidedReason::UnstatedFact(MissingFact::Apartness {
                head,
                ground: UnvaluedHead::UnstatedAnywhereApartness,
                constructor,
            })) if &**head == head_name && &**constructor == constructor_name
        )
    };
    const SUBJECT: &str = r#"get{}(done{}(), \dv{SortNum{}}("5"))"#;
    const NONE: &str = r"\top{R}()";
    const POSITIVE: &str = r#"\equals{SortBool{}, R}(gtNum{}(N:SortNum{}, \dv{SortNum{}}("0")), \dv{SortBool{}}("true"))"#;
    for (right, requires, bounded) in [
        (r"look{}(plus{}(L:SortNum{}, N:SortNum{}))", NONE, true),
        (r"fexp{}(plus{}(L:SortNum{}, N:SortNum{}))", NONE, false),
        (r"look{}(plus{}(L:SortNum{}, N:SortNum{}))", POSITIVE, true),
        (r"fexp{}(plus{}(L:SortNum{}, N:SortNum{}))", POSITIVE, false),
    ] {
        let definition = anywhere_root_classes_text(right, requires);
        let matching = |pattern: &str, subject: &str| {
            match_terms_in_definition(
                MatchMode::Rewrite,
                &definition,
                &internal_term(&definition, pattern),
                &internal_term(&definition, subject),
            )
        };
        let undecided_unread_at = |pattern: &str, subject: &str, constructor: &str| {
            for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
                let scope = mode.map(ReadingScope::enter);
                let result = matching(pattern, subject);
                assert!(
                    unstated(&result, "get", constructor),
                    "{right} {requires} {pattern} {subject} {mode:?}: {result:?}"
                );
                if let Some(scope) = scope {
                    assert_eq!(
                        (scope.readings(), scope.opened()),
                        (Vec::new(), None),
                        "{right} {pattern} {subject} {mode:?}"
                    );
                }
            }
        };
        let undecided_unread =
            |pattern: &str, constructor: &str| undecided_unread_at(pattern, SUBJECT, constructor);
        let decided_by_row = |pattern: &str| {
            let open = matching(pattern, SUBJECT);
            assert!(
                crate::support::open_on_anywhere_row(&open),
                "{right} {requires} {pattern}: {open:?}"
            );
            {
                let scope = ReadingScope::enter(ReadingMode::Default);
                let refuted = matching(pattern, SUBJECT);
                assert!(
                    matches!(refuted, MatchResult::Failed(_)),
                    "{right} {requires} {pattern}: {refuted:?}"
                );
                assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
            }
            {
                let scope = ReadingScope::enter(ReadingMode::Strict);
                let stopped = matching(pattern, SUBJECT);
                assert!(
                    !matches!(stopped, MatchResult::Failed(_)),
                    "{pattern}: {stopped:?}"
                );
                assert_eq!(
                    (scope.readings(), scope.opened()),
                    (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into())),
                    "{pattern}"
                );
            }
        };

        if bounded {
            decided_by_row("done{}()");
            // In `get`'s class, decided one level below the roots
            // (congruence-apart-one-level): the subject's one form is `(get, {done}, ..)`,
            // which `get(arr(L), N)` does not admit, and the patterns' forms reach `get` only as
            // `(get, {arr}, ..)`.
            decided_by_row("look{}(X:SortNum{})");
            decided_by_row("go{}(X:SortExp{})");
            // The contrast: a subject whose first argument is an `arr` term may be the
            // equation's instance, `look(plus(L, N))`: the forms meet, and the pair is unstated
            // as before the ruling.
            for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
                let scope = mode.map(ReadingScope::enter);
                let result = matching(
                    "look{}(X:SortNum{})",
                    "get{}(arr{}(L:SortNum{}), N:SortNum{})",
                );
                assert!(
                    left_to_the_equation(&result),
                    "{right} {requires} {mode:?}: {result:?}"
                );
                if let Some(scope) = scope {
                    assert_eq!((scope.readings(), scope.opened()), (Vec::new(), None));
                }
            }
        } else {
            undecided_unread("done{}()", "done");
            undecided_unread("look{}(X:SortNum{})", "look");
        }
        undecided_unread("m{}(X:SortInt{}, Y:SortInt{})", "m");

        let same_root = matching(
            r#"look{}(\dv{SortNum{}}("3"))"#,
            r#"look{}(plus{}(\dv{SortNum{}}("1"), \dv{SortNum{}}("2")))"#,
        );
        let to_plus = |term: &k_rust_backend::term::Term| {
            matches!(
                term.kind(),
                k_rust_backend::term::TermKind::Application { symbol, .. } if &*symbol.name == "plus"
            )
        };
        assert!(
            matches!(
                &same_root,
                MatchResult::Indeterminate { remainder, .. }
                    if remainder.len() == 1 && to_plus(&remainder[0].1)
            ),
            "{right}: {same_root:?}"
        );
    }
}

/// SIMPLE's array access in miniature, with its injections (simple.md:647-651, :1148): the
/// sorts `SortId` (constructors `a()`, `b()`) and `SortVal` (constructors `arr(Num)`,
/// `nothing()`), each a subsort of `SortExp` with no common subsort, the index sort `SortIdx`
/// (constructors `one(Num)` and `cons(Num, Idx)`, SIMPLE's index lists), the function
/// `plus(Num, Num)`, the constructor `look(Num)` of `SortExp` (SIMPLE's `lookup`), and the
/// production `get(Exp, Idx)` of `SortExp` (SIMPLE's `_[_]`), with neither `function{}()` nor
/// `constructor{}()`, heading the anywhere equations
/// `get(inj{Val, Exp}(arr(L)), one(N)) = look(plus(L, N))` and
/// `get(inj{Val, Exp}(V), cons(N, I)) = get(get(inj{Val, Exp}(V), one(N)), I)` (SIMPLE's
/// `V:Val[N1, N2, Vs] => V[N1][N2, Vs]`), their first arguments bound by membership as kompile
/// writes them.
fn simple_array_access_text() -> BackendDefinition {
    load(&simple_array_access(GET_WITH_FUNCTIONAL_AXIOM))
}

/// Whether `result` is a match left with one remainder, the pair itself against an application
/// of `get`: the subject is an instance of the anywhere equation
/// `get(arr(L), N) = look(plus(L, N))`, so its root forms meet the constructor's, nothing
/// refutes the pair, and it is left to the equation.
fn left_to_the_equation(result: &MatchResult) -> bool {
    matches!(
        result,
        MatchResult::Indeterminate { remainder, .. }
            if remainder.len() == 1
                && matches!(
                    remainder[0].1.kind(),
                    k_rust_backend::term::TermKind::Application { symbol, .. }
                        if &*symbol.name == "get"
                )
    )
}

/// The sentences of [`simple_array_access_text`]: [`SIMPLE_ARRAY_SIGNATURE`], `get`'s
/// declaration `get` ([`GET_WITH_FUNCTIONAL_AXIOM`] there) and [`SIMPLE_ARRAY_EQUATIONS`].
fn simple_array_access(get: &str) -> String {
    format!("{SIMPLE_ARRAY_SIGNATURE}{get}{SIMPLE_ARRAY_EQUATIONS}")
}

/// `get` as kompile writes an anywhere production: `anywhere{}()`, `functional{}()` and
/// `injective{}()`, and its functional axiom, which states its value (kk:t818 (4)).
const GET_WITH_FUNCTIONAL_AXIOM: &str = r#"
  symbol get{}(SortExp{}, SortIdx{}) : SortExp{} [anywhere{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(V:SortExp{}, \equals{SortExp{}, R}(V:SortExp{}, get{}(X:SortExp{}, Y:SortIdx{}))) []
"#;

/// `get` as krust's frontend writes it for the LLVM target: `anywhere{}()` and
/// `value-production{}()`, no `functional{}()`, no `function{}()` and no functional axiom, so
/// no written sentence states its value, which is kk:t491-anywhere-production-value's
/// `is-value` alone.
const GET_VALUE_PRODUCTION: &str = r#"
  symbol get{}(SortExp{}, SortIdx{}) : SortExp{} [anywhere{}(), value-production{}()]
"#;

/// `get` as [`GET_VALUE_PRODUCTION`] with the `function{}()` the Rust/Haskell target writes
/// beside `value-production{}()` for KORE verifiers (docs/compatibility.md, "value-production").
/// kk:t401-inj-ctor-distinct's scope test reads the written `function{}()` as written
/// ([ruling.kore] (4)), so `get` is out of it.
const GET_VALUE_PRODUCTION_WITH_FUNCTION: &str = r#"
  symbol get{}(SortExp{}, SortIdx{}) : SortExp{} [anywhere{}(), function{}(), value-production{}()]
"#;

/// `get` as [`GET_WITH_FUNCTIONAL_AXIOM`] without the axiom: `functional{}()` alone, so its one
/// value is kk:t397-functional-attribute-alone's `functional-axiom` and nothing else.
const GET_FUNCTIONAL_ALONE: &str = r#"
  symbol get{}(SortExp{}, SortIdx{}) : SortExp{} [anywhere{}(), functional{}(), injective{}()]
"#;

/// The sorts and the symbols of [`simple_array_access_text`] but `get`.
const SIMPLE_ARRAY_SIGNATURE: &str = r#"
  hooked-sort SortNum{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortId{} []
  sort SortVal{} []
  sort SortExp{} []
  symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
  symbol plus{}(SortNum{}, SortNum{}) : SortNum{} [function{}(), functional{}()]
  symbol a{}() : SortId{} [constructor{}(), functional{}()]
  symbol b{}() : SortId{} [constructor{}(), functional{}()]
  symbol arr{}(SortNum{}) : SortVal{} [constructor{}(), functional{}(), injective{}()]
  symbol nothing{}() : SortVal{} [constructor{}(), functional{}()]
  symbol look{}(SortNum{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  sort SortIdx{} []
  symbol one{}(SortNum{}) : SortIdx{} [constructor{}(), functional{}(), injective{}()]
  symbol cons{}(SortNum{}, SortIdx{}) : SortIdx{} [constructor{}(), functional{}(), injective{}()]
"#;

/// The subsort axioms and the anywhere equations of [`simple_array_access_text`].
const SIMPLE_ARRAY_EQUATIONS: &str = r#"
  axiom{R} \exists{R}(V:SortExp{}, \equals{SortExp{}, R}(V:SortExp{}, inj{SortId{}, SortExp{}}(F:SortId{})))
      [subsort{SortId{}, SortExp{}}()]
  axiom{R} \exists{R}(V:SortExp{}, \equals{SortExp{}, R}(V:SortExp{}, inj{SortVal{}, SortExp{}}(F:SortVal{})))
      [subsort{SortVal{}, SortExp{}}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, inj{SortVal{}, SortExp{}}(arr{}(L:SortNum{}))), \and{R}(\in{SortIdx{}, R}(X1:SortIdx{}, one{}(N:SortNum{})), \top{R}()))),
      \equals{SortExp{}, R}(get{}(X0:SortExp{}, X1:SortIdx{}), \and{SortExp{}}(look{}(plus{}(L:SortNum{}, N:SortNum{})), \top{SortExp{}}()))
  ) [label{}("array-lookup"), anywhere{}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, inj{SortVal{}, SortExp{}}(V:SortVal{})), \and{R}(\in{SortIdx{}, R}(X1:SortIdx{}, cons{}(N:SortNum{}, I:SortIdx{})), \top{R}()))),
      \equals{SortExp{}, R}(get{}(X0:SortExp{}, X1:SortIdx{}), \and{SortExp{}}(get{}(get{}(inj{SortVal{}, SortExp{}}(V:SortVal{}), one{}(N:SortNum{})), I:SortIdx{}), \top{SortExp{}}()))
  ) [label{}("array-split"), anywhere{}()]
"#;

/// [`simple_array_access_text`] with SIMPLE's heating of an array access in miniature
/// (simple.md:1143-1148): the free constructors `lv(Exp)` (SIMPLE's `lvalue`), `loc(Num)` and
/// `heated(Exp)`, the total function `isval(Exp)`, true at an injection from `SortVal` (SIMPLE's
/// `isKResult`, true at a value), and the rules `lv(look(N)) => loc(N)` and
/// `lv(get(E, H)) => heated(E) requires isval(E) = value`, the heating rule of
/// `context lvalue(HOLE::Exp[_::Exps])` where `value` is `false`.
fn simple_heating_text(value: &str) -> BackendDefinition {
    load(&format!(
        r#"{}
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  symbol lv{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol loc{{}}(SortNum{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol heated{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol isval{{}}(SortExp{{}}) : SortBool{{}} [function{{}}(), functional{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, inj{{SortVal{{}}, SortExp{{}}}}(V:SortVal{{}})), \top{{R}}())),
      \equals{{SortBool{{}}, R}}(isval{{}}(X0:SortExp{{}}), \and{{SortBool{{}}}}(\dv{{SortBool{{}}}}("true"), \top{{SortBool{{}}}}()))
  ) [label{{}}("isval-val")]
  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(lv{{}}(look{{}}(N:SortNum{{}})), \top{{SortExp{{}}}}()),
      \and{{SortExp{{}}}}(loc{{}}(N:SortNum{{}}), \top{{SortExp{{}}}}())) [label{{}}("lookup")]
  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(lv{{}}(get{{}}(E:SortExp{{}}, H:SortIdx{{}})),
          \equals{{SortBool{{}}, SortExp{{}}}}(\dv{{SortBool{{}}}}("{value}"), isval{{}}(E:SortExp{{}}))),
      \and{{SortExp{{}}}}(heated{{}}(E:SortExp{{}}), \top{{SortExp{{}}}}())) [label{{}}("heat")]
"#,
        simple_array_access(GET_WITH_FUNCTIONAL_AXIOM)
    ))
}

/// k-rust-a8's ruling Q1 (2026-12-02, restated 2026-12-03) on [`simple_heating_text`], from
/// `lv(look(5))` (SIMPLE's stop at `lvalue(lookup(2))`): where a rule's `requires` excludes every
/// instance the anywhere equations' congruence relates, the `requires` decides the pair.
///
/// `get(E, H)` against `look(5)` is not decided one level below the root classes: `look`'s root
/// forms are `(look, ..)` and `(get, {inj from Val of arr}, {one})`, which meets `get(E, H)`'s.
/// So an instance of the heating rule's left side related to the subject has `E` an injection
/// from `SortVal`, where `isval(E)` is true.
///
/// - `requires isval(E) = false` excludes every related instance: the heating rule does not
///   apply under `congruence-apart` (the closure of the forms is that reading's), so a default
///   run steps by the lookup rule alone to `loc(5)`, stuck, recording the reading; a strict run
///   stops at `lv(look(5))`, opening kk:t818's point and taking no reading.
/// - The contrast, `requires isval(E) = true`, which differs only in the value: the related
///   instances satisfy it, so nothing decides the heating rule, and the run stops at
///   `lv(look(5))` in both modes on the unstated apartness of `get` and `look`, taking no reading.
#[test]
fn a_requires_false_at_every_related_instance_decides_an_anywhere_pair() {
    use k_rust_backend::matching::MissingFact;
    const INITIAL: &str = r#"lv{}(look{}(\dv{SortNum{}}("5")))"#;
    let decided = simple_heating_text("false");
    let start = internal_term(&decided, INITIAL);
    let end = internal_term(&decided, r#"loc{}(\dv{SortNum{}}("5"))"#);
    let default = run(&decided, INITIAL, ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if leaf.pattern.term == end
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings().contains(&crate::support::CONGRUENCE_APART)
        ),
        "{default:#?}"
    );
    let strict = run(&decided, INITIAL, ReadingMode::Strict);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if leaf.pattern.term == start
                && matches!(
                    &leaf.halt_reason,
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                        if rule_id == "heat" && *points == OpenPoint::KORE_ANYWHERE_APART
                )
                && leaf.readings().is_empty()
        ),
        "{strict:#?}"
    );

    let contrast = simple_heating_text("true");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let leaves = run(&contrast, INITIAL, mode);
        assert!(
            matches!(
                leaves.as_slice(),
                [leaf] if leaf.pattern.term == start
                    && matches!(&leaf.halt_reason, HaltReason::Indeterminate(
                        IndeterminateReason::UnstatedFact {
                            fact: MissingFact::Apartness { head, constructor, .. },
                            ..
                        }) if &**head == "get" && &**constructor == "look")
                    && leaf.readings().is_empty()
            ),
            "{mode:?}: {leaves:#?}"
        );
    }
}

/// [`simple_heating_text`]'s heating rule under a configuration `top(Exp, Tag, Tag)` whose last
/// two arguments stand for SIMPLE's thread id, which kompile's thread-cell rules write twice
/// (once as the thread map's key, once in the thread's `<id>` cell): the heating rule
/// `top(lv(get(E, H)), T, T) => top(heated(E), T, T) requires ..` writes one variable twice.
/// `tag(Num)` is a free constructor whose one value no sentence states and no
/// `functional{}()` claims, so it rests on kk:t400-ctor-functional's `one-value`. There is no
/// other rule, so a run where the heating rule does not apply is stuck at its start, and a
/// start asks no count: its readings are what the heating rule's decision took, and no step's
/// or end's (a step's end would ask `tag`'s count itself).
///
/// `requires` is the heating rule's condition: [`REQUIRES_READS_THE_ID`] or
/// [`REQUIRES_LEAVES_THE_ID`], each with `{value}` in place.
fn simple_heating_under_a_shared_id(requires: &str, value: &str) -> BackendDefinition {
    let requires = requires.replace("{value}", value);
    load(&format!(
        r#"{}
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort SortTag{{}} []
  symbol tag{{}}(SortNum{{}}) : SortTag{{}} [constructor{{}}(), injective{{}}()]
  symbol top{{}}(SortExp{{}}, SortTag{{}}, SortTag{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol lv{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol loc{{}}(SortNum{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol heated{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol isval{{}}(SortExp{{}}) : SortBool{{}} [function{{}}(), functional{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, inj{{SortVal{{}}, SortExp{{}}}}(V:SortVal{{}})), \top{{R}}())),
      \equals{{SortBool{{}}, R}}(isval{{}}(X0:SortExp{{}}), \and{{SortBool{{}}}}(\dv{{SortBool{{}}}}("true"), \top{{SortBool{{}}}}()))
  ) [label{{}}("isval-val")]
  symbol isvalat{{}}(SortExp{{}}, SortTag{{}}) : SortBool{{}} [function{{}}(), functional{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, inj{{SortVal{{}}, SortExp{{}}}}(V:SortVal{{}})), \and{{R}}(\in{{SortTag{{}}, R}}(X1:SortTag{{}}, tag{{}}(M:SortNum{{}})), \top{{R}}()))),
      \equals{{SortBool{{}}, R}}(isvalat{{}}(X0:SortExp{{}}, X1:SortTag{{}}), \and{{SortBool{{}}}}(\dv{{SortBool{{}}}}("true"), \top{{SortBool{{}}}}()))
  ) [label{{}}("isvalat-val")]
  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(top{{}}(lv{{}}(get{{}}(E:SortExp{{}}, H:SortIdx{{}})), T:SortTag{{}}, T:SortTag{{}}),
          {requires}),
      \and{{SortExp{{}}}}(top{{}}(heated{{}}(E:SortExp{{}}), T:SortTag{{}}, T:SortTag{{}}), \top{{SortExp{{}}}}())) [label{{}}("heat")]
"#,
        simple_array_access(GET_WITH_FUNCTIONAL_AXIOM)
    ))
}

/// The heating rule's `requires isvalat(E, T) = value` of [`simple_heating_under_a_shared_id`]:
/// it reads the twice-written `T`, and `isvalat(E, tag(M))` is true wherever `E` is an injection
/// from `SortVal`.
const REQUIRES_READS_THE_ID: &str = r#"\equals{SortBool{}, SortExp{}}(\dv{SortBool{}}("{value}"), isvalat{}(E:SortExp{}, T:SortTag{}))"#;

/// The heating rule's `requires isval(E) = value` of [`simple_heating_under_a_shared_id`], as
/// SIMPLE's heating rules write `isKResult` of the heated term alone: it does not read `T`.
const REQUIRES_LEAVES_THE_ID: &str =
    r#"\equals{SortBool{}, SortExp{}}(\dv{SortBool{}}("{value}"), isval{}(E:SortExp{}))"#;

/// k-rust-a8's ruling Q1 (2026-12-02, restated 2026-12-03) where the rule's left side writes a
/// variable twice (lane MATRIXHALT: SIMPLE's heating rules for `lvalue(_[_])` bind the thread id
/// twice, and halted at `lvalue(lookup(4))`): the related instances of `get(E, H)` are built
/// from the other pairs' bindings, `T` bound twice to `tag(1)`, and a `requires` instantiated
/// by them that reads `T` speaks of every instance only where `tag(1)` denotes at most one
/// element. So the exclusion rests on kk:t818-kore-anywhere-apart's `congruence-apart` and on
/// `tag`'s one value (kk:t400-ctor-functional's `one-value`), as a success binding `T` twice
/// does.
///
/// - `requires isvalat(E, T) = false` ([`REQUIRES_READS_THE_ID`]): the heating rule does not
///   apply, so a default run is stuck at its start, recording both readings and no other; a
///   strict run stops at the heating rule on kk:t818's point, the first asked, taking no
///   reading.
/// - The contrast, `requires isvalat(E, T) = true`, which differs only in the value: the
///   related instances satisfy it, so nothing decides the heating rule, and the run stops at
///   the start in both modes on the unstated apartness of `get` and `look`.
///
/// [`a_requires_that_does_not_read_a_variable_bound_twice_decides_without_its_one_value`] is the
/// contrast in what the `requires` reads.
#[test]
fn a_requires_false_at_every_related_instance_decides_past_a_variable_bound_twice() {
    use k_rust_backend::matching::MissingFact;
    let decided = simple_heating_under_a_shared_id(REQUIRES_READS_THE_ID, "false");
    let start = internal_term(&decided, SHARED_ID_INITIAL);
    let default = run(&decided, SHARED_ID_INITIAL, ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if stuck_at_the_start(&decided, leaf)
                && leaf.readings()
                    == [crate::support::ONE_VALUE, crate::support::CONGRUENCE_APART]
        ),
        "{default:#?}"
    );
    let strict = run(&decided, SHARED_ID_INITIAL, ReadingMode::Strict);
    assert!(
        matches!(strict.as_slice(), [leaf] if stopped_on_the_row_at_heating(&decided, leaf)),
        "{strict:#?}"
    );

    let contrast = simple_heating_under_a_shared_id(REQUIRES_READS_THE_ID, "true");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let leaves = run(&contrast, SHARED_ID_INITIAL, mode);
        assert!(
            matches!(
                leaves.as_slice(),
                [leaf] if leaf.pattern.term == start
                    && matches!(&leaf.halt_reason, HaltReason::Indeterminate(
                        IndeterminateReason::UnstatedFact {
                            fact: MissingFact::Apartness { head, constructor, .. },
                            ..
                        }) if &**head == "get" && &**constructor == "look")
            ),
            "{mode:?}: {leaves:#?}"
        );
    }
}

/// k-rust-a8's Q44 (2026-12-04) on [`simple_heating_under_a_shared_id`]: SIMPLE's heating rules
/// write the thread id twice but their `requires` reads only the heated term,
/// `requires isval(E) = false` ([`REQUIRES_LEAVES_THE_ID`]). That `requires` is false at every
/// related instance whatever element either occurrence of `T` names, and two occurrences naming
/// two elements only keep the left side from matching, so the exclusion rests on
/// kk:t818-kore-anywhere-apart's `congruence-apart` alone, not on `tag`'s one value
/// (kk:t400-ctor-functional's `one-value`).
///
/// - A default run is stuck at its start, the heating rule excluded, recording
///   `congruence-apart` alone, not `one-value`; a strict run stops at the heating rule on
///   kk:t818's point, taking no reading.
/// - The contrast, which differs only in that the `requires` reads `T` (`isvalat(E, T)`,
///   [`REQUIRES_READS_THE_ID`], `isvalat` true where `isval` is): the default run is stuck at
///   the same start recording `one-value` beside `congruence-apart`
///   ([`a_requires_false_at_every_related_instance_decides_past_a_variable_bound_twice`]).
#[test]
fn a_requires_that_does_not_read_a_variable_bound_twice_decides_without_its_one_value() {
    let decided = simple_heating_under_a_shared_id(REQUIRES_LEAVES_THE_ID, "false");
    let default = run(&decided, SHARED_ID_INITIAL, ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if stuck_at_the_start(&decided, leaf)
                && leaf.readings() == [crate::support::CONGRUENCE_APART]
        ),
        "{default:#?}"
    );
    let strict = run(&decided, SHARED_ID_INITIAL, ReadingMode::Strict);
    assert!(
        matches!(strict.as_slice(), [leaf] if stopped_on_the_row_at_heating(&decided, leaf)),
        "{strict:#?}"
    );

    let reads = simple_heating_under_a_shared_id(REQUIRES_READS_THE_ID, "false");
    let default = run(&reads, SHARED_ID_INITIAL, ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if stuck_at_the_start(&reads, leaf)
                && leaf.readings()
                    == [crate::support::ONE_VALUE, crate::support::CONGRUENCE_APART]
        ),
        "{default:#?}"
    );
}

/// The start of [`simple_heating_under_a_shared_id`]'s runs: `lv(look(5))` under the thread id
/// `tag(1)`, written twice.
const SHARED_ID_INITIAL: &str = r#"top{}(lv{}(look{}(\dv{SortNum{}}("5"))), tag{}(\dv{SortNum{}}("1")), tag{}(\dv{SortNum{}}("1")))"#;

/// Whether `leaf` is stuck at [`SHARED_ID_INITIAL`], the heating rule excluded.
fn stuck_at_the_start(definition: &BackendDefinition, leaf: &ExecutionLeaf) -> bool {
    leaf.pattern.term == internal_term(definition, SHARED_ID_INITIAL)
        && matches!(leaf.halt_reason, HaltReason::Stuck)
}

/// Whether `leaf` stopped at [`SHARED_ID_INITIAL`] on kk:t818-kore-anywhere-apart's point at the
/// heating rule, taking no reading: strict mode's stop where the exclusion asks the row first.
fn stopped_on_the_row_at_heating(definition: &BackendDefinition, leaf: &ExecutionLeaf) -> bool {
    leaf.pattern.term == internal_term(definition, SHARED_ID_INITIAL)
        && matches!(
            &leaf.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                if rule_id == "heat" && *points == OpenPoint::KORE_ANYWHERE_APART
        )
        && leaf.readings().is_empty()
}

/// k-rust-a8's ruling of 2026-12-03 on kk:t818-kore-anywhere-apart (7),
/// congruence-apart-one-level, on [`simple_array_access_text`]: `get`'s class of side roots is
/// `{get, look}`, so `look(X)` against an application of `get` is not decided by the root
/// classes; it is decided one level below them.
///
/// - `get(inj{Id, Exp}(a()), I)`, SIMPLE's `a[i]` with `a` an identifier and an index that
///   tells nothing: its one root form is `(get, {inj from Id}, ..)`. Neither equation's left
///   side admits it (an injection from `SortVal` shares no value with one from `SortId`, the
///   sorts having no common subsort), nor the split equation's right side, whose first
///   argument is in `get`'s class, which holds no injection (the ruling's `R`). Admitted there,
///   it would step back to `(get, {inj from Val}, ..)` and on to forms meeting `look`'s.
///   `look(X)`'s forms are `(look, ..)` and, through the array equation's right side,
///   `(get, {inj from Val of arr}, {one})`, apart from the subject's at the first argument. So
///   the pair is decided as a pair of disjoint root classes is: open on the row's point with no
///   scope, refuted under `congruence-apart` in a default scope, the point opened and nothing
///   refuted in a strict one.
/// - `get(inj{Val, Exp}(nothing()), one(5))`: an injection from `SortVal` too, of a constructor
///   at the root of no anywhere side that is not `arr`: decided alike.
/// - The contrast, `get(inj{Val, Exp}(arr(L)), one(N))`, which differs only in the first
///   argument: the array equation's left side admits it, it is `look(plus(L, N))`, and nothing
///   refutes the pair
///   in any mode: the pair is left to the equation ([`left_to_the_equation`]), with no reading
///   recorded and no point opened.
#[test]
fn anywhere_forms_decide_simples_array_access_against_lookup() {
    let definition = simple_array_access_text();
    let matching = |pattern: &str, subject: &str| {
        match_terms_in_definition(
            MatchMode::Rewrite,
            &definition,
            &internal_term(&definition, pattern),
            &internal_term(&definition, subject),
        )
    };
    const PATTERN: &str = "look{}(X:SortNum{})";
    for subject in [
        "get{}(inj{SortId{}, SortExp{}}(a{}()), I:SortIdx{})",
        r#"get{}(inj{SortVal{}, SortExp{}}(nothing{}()), one{}(\dv{SortNum{}}("5")))"#,
    ] {
        let open = matching(PATTERN, subject);
        assert!(
            crate::support::open_on_anywhere_row(&open),
            "{subject}: {open:?}"
        );
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let refuted = matching(PATTERN, subject);
            assert!(
                matches!(refuted, MatchResult::Failed(_)),
                "{subject}: {refuted:?}"
            );
            assert_eq!(
                scope.readings(),
                [crate::support::CONGRUENCE_APART],
                "{subject}"
            );
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let stopped = matching(PATTERN, subject);
            assert!(
                !matches!(stopped, MatchResult::Failed(_)),
                "{subject}: {stopped:?}"
            );
            assert_eq!(
                (scope.readings(), scope.opened()),
                (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into())),
                "{subject}"
            );
        }
    }
    const INSTANCE: &str =
        "get{}(inj{SortVal{}, SortExp{}}(arr{}(L:SortNum{})), one{}(N:SortNum{}))";
    for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
        let scope = mode.map(ReadingScope::enter);
        let result = matching(PATTERN, INSTANCE);
        assert!(left_to_the_equation(&result), "{mode:?}: {result:?}");
        if let Some(scope) = scope {
            assert_eq!(
                (scope.readings(), scope.opened()),
                (Vec::new(), None),
                "{mode:?}"
            );
        }
    }
}

/// The target-pattern twin of [`anywhere_forms_decide_simples_array_access_against_lookup`]:
/// a search pattern `look(X)` against the state `get(inj{Id, Exp}(a()), one(2))`, SIMPLE's
/// `a[2]` with `a` an identifier, kk:t818-kore-anywhere-apart (7)'s worked example. The state's
/// root is fixed as a normal form (no anywhere equation's left side admits it), and an
/// implication compares no such root by the root policy; the pair is decided by the same root
/// forms as a rule's pattern is: apart at the first argument, so a default search finds no
/// match, completes, and records `congruence-apart`; the implication match itself is refuted
/// recording it. A strict search records nothing, leaves the state's match incomplete and finds
/// no match; the implication match opens the row's point and refutes nothing.
///
/// The cause is the apartness of the forms: the state `get(inj{Val, Exp}(arr(3)), one(2))`,
/// which differs only in the first argument, is `look(plus(3, 2))` by the array equation, and
/// a default search for `look(X)` matches it, recording no `congruence-apart`.
#[test]
fn a_target_pattern_is_decided_by_anywhere_forms_against_a_normal_form_state() {
    let definition = simple_array_access_text();
    const PATTERN: &str = "look{}(X:SortNum{})";
    const STATE: &str = r#"get{}(inj{SortId{}, SortExp{}}(a{}()), one{}(\dv{SortNum{}}("2")))"#;
    let implied = || {
        match_terms_in_definition(
            MatchMode::Implies,
            &definition,
            &internal_term(&definition, PATTERN),
            &internal_term(&definition, STATE),
        )
    };
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let refuted = implied();
        assert!(matches!(refuted, MatchResult::Failed(_)), "{refuted:?}");
        assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let stopped = implied();
        assert!(!matches!(stopped, MatchResult::Failed(_)), "{stopped:?}");
        assert_eq!(
            (scope.readings(), scope.opened()),
            (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into()))
        );
    }
    let search = |state: &str, mode| {
        pattern_searches(&definition, state, PATTERN, SearchType::Star, 1, mode).0
    };
    let default = search(STATE, ReadingMode::Default);
    assert!(
        default.matches.is_empty() && default.is_complete(),
        "{:?} {:?}",
        default.matches.len(),
        default
            .incomplete
            .iter()
            .map(|entry| matches!(entry, IncompleteSearch::DepthBound { .. }))
            .collect::<Vec<_>>()
    );
    assert!(default.readings.contains(&crate::support::CONGRUENCE_APART));
    let strict = search(STATE, ReadingMode::Strict);
    assert!(
        strict.matches.is_empty() && !strict.is_complete(),
        "{:?} {:?}",
        strict.matches.len(),
        strict.incomplete.len()
    );
    assert!(!strict.readings.contains(&crate::support::CONGRUENCE_APART));
    let contrast = search(
        r#"get{}(inj{SortVal{}, SortExp{}}(arr{}(\dv{SortNum{}}("3"))), one{}(\dv{SortNum{}}("2")))"#,
        ReadingMode::Default,
    );
    assert_eq!(contrast.matches.len(), 1);
    assert!(
        !contrast
            .readings
            .contains(&crate::support::CONGRUENCE_APART)
    );
}

/// [`simple_array_access_text`]'s signature and `get` ([`GET_WITH_FUNCTIONAL_AXIOM`]) with
/// SIMPLE's index lists written as its overloaded `_,_` (simple.md:178-185, :314-316, all
/// `overload(Exps)`): the element sort `SortBot` below `SortVal` (SIMPLE's `Bottom`, simple.md:315),
/// `SortNum` below `SortVal` (`Val ::= Int`, simple.md:310), the list sorts `SortIds`, `SortVals`
/// and `SortBots` below the index sort `SortIdx` (SIMPLE's `Exps`), and their conses
/// `exps(Exp, Idx)`, `ids(Id, Ids)`, `vals(Val, Vals)` and `bots(Bot, Bots)` with their empty
/// lists, related by their `symbol-overload` equations; the least productions (`ids`, `bots`,
/// `dotBots`) are constructors, every greater one an `anywhere` symbol without `constructor`.
/// The anywhere equations are SIMPLE's `array(L, _)[N:Int] => lookup(L +Int N)` and
/// `V:Val[N1:Int, N2:Int, Vs:Vals] => V[N1][N2, Vs]` (simple.md:647-651) over these lists.
///
/// With `ids_over_bots`, `SortBots` is below `SortIds` too (`Ids ::= Bottoms`, simple.md:185), so
/// `SortIds` and `SortVals` share `SortBots` (simple.md:316), and `dotIds` overloads `dotBots`;
/// without it, `SortIds` and `SortVals` have no common lower sort and `dotIds` is Ids' least empty
/// list, a constructor. [`simple_identifier_index`] is the index list `a` of each text.
fn simple_index_list_text(ids_over_bots: bool) -> BackendDefinition {
    load(&simple_index_list(ids_over_bots))
}

/// The sentences of [`simple_index_list_text`].
fn simple_index_list(ids_over_bots: bool) -> String {
    simple_index_list_with(ids_over_bots, ONE_ITEM_LOOKUP_INDEX, true)
}

/// The overload axiom of sort `sort` naming `greater` over `lesser`, writing `left = right`.
fn overload_axiom(sort: &str, left: &str, right: &str, greater: &str, lesser: &str) -> String {
    format!(
        "  axiom{{}} \\equals{{{sort}{{}}, {sort}{{}}}}({left}, {right})\n      [symbol-overload{{}}({greater}{{}}(), {lesser}{{}}())]\n"
    )
}

/// The index list SIMPLE's array equation writes, `[N:Int]`: one item.
const ONE_ITEM_LOOKUP_INDEX: &str = r#"inj{SortVals{}, SortIdx{}}(vals{}(inj{SortNum{}, SortVal{}}(N:SortNum{}), inj{SortBots{}, SortVals{}}(dotBots{}())))"#;

/// [`ONE_ITEM_LOOKUP_INDEX`] with a second item: the contrast whose length the split
/// equation's `[N1, N2, Vs]` meets.
const TWO_ITEM_LOOKUP_INDEX: &str = r#"inj{SortVals{}, SortIdx{}}(vals{}(inj{SortNum{}, SortVal{}}(N:SortNum{}), vals{}(inj{SortNum{}, SortVal{}}(M:SortNum{}), inj{SortBots{}, SortVals{}}(dotBots{}()))))"#;

/// The sentences of [`simple_index_list_text`], the array equation's index list
/// `lookup_index`; with `overloads_written`, every overload axiom writes its equation as kompile
/// does, without it the axiom of `exps` over `vals` writes the step only at the empty tail, so
/// that elsewhere only its attribute names the pair (kk:t407-overload-uncovered [ruling.kore]
/// (2): the attribute names the family's members whatever its axiom's pattern).
fn simple_index_list_with(
    ids_over_bots: bool,
    lookup_index: &str,
    overloads_written: bool,
) -> String {
    let overloads = [
        (
            "SortIdx",
            r"exps{}(inj{SortBot{}, SortExp{}}(K0:SortBot{}), inj{SortBots{}, SortIdx{}}(K1:SortBots{}))",
            r"inj{SortBots{}, SortIdx{}}(bots{}(K0:SortBot{}, K1:SortBots{}))",
            "exps",
            "bots",
        ),
        (
            "SortIdx",
            r"dotExps{}()",
            r"inj{SortBots{}, SortIdx{}}(dotBots{}())",
            "dotExps",
            "dotBots",
        ),
        (
            "SortIdx",
            r"exps{}(inj{SortId{}, SortExp{}}(K0:SortId{}), inj{SortIds{}, SortIdx{}}(K1:SortIds{}))",
            r"inj{SortIds{}, SortIdx{}}(ids{}(K0:SortId{}, K1:SortIds{}))",
            "exps",
            "ids",
        ),
        if overloads_written {
            (
                "SortIdx",
                r"exps{}(inj{SortVal{}, SortExp{}}(K0:SortVal{}), inj{SortVals{}, SortIdx{}}(K1:SortVals{}))",
                r"inj{SortVals{}, SortIdx{}}(vals{}(K0:SortVal{}, K1:SortVals{}))",
                "exps",
                "vals",
            )
        } else {
            // The step written at one instance only, the empty tail: elsewhere only the
            // attribute names the pair.
            (
                "SortIdx",
                r"exps{}(inj{SortVal{}, SortExp{}}(K0:SortVal{}), inj{SortVals{}, SortIdx{}}(dotVals{}()))",
                r"inj{SortVals{}, SortIdx{}}(vals{}(K0:SortVal{}, dotVals{}()))",
                "exps",
                "vals",
            )
        },
        (
            "SortVals",
            r"vals{}(inj{SortBot{}, SortVal{}}(K0:SortBot{}), inj{SortBots{}, SortVals{}}(K1:SortBots{}))",
            r"inj{SortBots{}, SortVals{}}(bots{}(K0:SortBot{}, K1:SortBots{}))",
            "vals",
            "bots",
        ),
        (
            "SortIdx",
            r"dotExps{}()",
            r"inj{SortIds{}, SortIdx{}}(dotIds{}())",
            "dotExps",
            "dotIds",
        ),
        (
            "SortIdx",
            r"dotExps{}()",
            r"inj{SortVals{}, SortIdx{}}(dotVals{}())",
            "dotExps",
            "dotVals",
        ),
        (
            "SortVals",
            r"dotVals{}()",
            r"inj{SortBots{}, SortVals{}}(dotBots{}())",
            "dotVals",
            "dotBots",
        ),
    ]
    .into_iter()
    .map(|(sort, left, right, greater, lesser)| overload_axiom(sort, left, right, greater, lesser))
    .collect::<String>();
    let (dot_ids, shared) = if ids_over_bots {
        (
            "anywhere{}(), functional{}(), injective{}()",
            r#"
  axiom{R} \exists{R}(V:SortIds{}, \equals{SortIds{}, R}(V:SortIds{}, inj{SortBots{}, SortIds{}}(F:SortBots{})))
      [subsort{SortBots{}, SortIds{}}()]
  axiom{} \equals{SortIds{}, SortIds{}}(dotIds{}(), inj{SortBots{}, SortIds{}}(dotBots{}()))
      [symbol-overload{}(dotIds{}(), dotBots{}())]
"#,
        )
    } else {
        ("constructor{}(), functional{}()", "")
    };
    format!(
        r#"{SIMPLE_ARRAY_SIGNATURE}{GET_WITH_FUNCTIONAL_AXIOM}
  sort SortBot{{}} []
  sort SortIds{{}} []
  sort SortVals{{}} []
  sort SortBots{{}} []
  symbol exps{{}}(SortExp{{}}, SortIdx{{}}) : SortIdx{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  symbol ids{{}}(SortId{{}}, SortIds{{}}) : SortIds{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol vals{{}}(SortVal{{}}, SortVals{{}}) : SortVals{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  symbol bots{{}}(SortBot{{}}, SortBots{{}}) : SortBots{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol dotExps{{}}() : SortIdx{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  symbol dotIds{{}}() : SortIds{{}} [{dot_ids}]
  symbol dotVals{{}}() : SortVals{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  symbol dotBots{{}}() : SortBots{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortId{{}}, SortExp{{}}}}(F:SortId{{}})))
      [subsort{{SortId{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortVal{{}}, SortExp{{}}}}(F:SortVal{{}})))
      [subsort{{SortVal{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortVal{{}}, \equals{{SortVal{{}}, R}}(V:SortVal{{}}, inj{{SortNum{{}}, SortVal{{}}}}(F:SortNum{{}})))
      [subsort{{SortNum{{}}, SortVal{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortVal{{}}, \equals{{SortVal{{}}, R}}(V:SortVal{{}}, inj{{SortBot{{}}, SortVal{{}}}}(F:SortBot{{}})))
      [subsort{{SortBot{{}}, SortVal{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortIdx{{}}, \equals{{SortIdx{{}}, R}}(V:SortIdx{{}}, inj{{SortIds{{}}, SortIdx{{}}}}(F:SortIds{{}})))
      [subsort{{SortIds{{}}, SortIdx{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortIdx{{}}, \equals{{SortIdx{{}}, R}}(V:SortIdx{{}}, inj{{SortVals{{}}, SortIdx{{}}}}(F:SortVals{{}})))
      [subsort{{SortVals{{}}, SortIdx{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortVals{{}}, \equals{{SortVals{{}}, R}}(V:SortVals{{}}, inj{{SortBots{{}}, SortVals{{}}}}(F:SortBots{{}})))
      [subsort{{SortBots{{}}, SortVals{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortNum{{}}, SortExp{{}}}}(F:SortNum{{}})))
      [subsort{{SortNum{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortBot{{}}, SortExp{{}}}}(F:SortBot{{}})))
      [subsort{{SortBot{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortIdx{{}}, \equals{{SortIdx{{}}, R}}(V:SortIdx{{}}, inj{{SortBots{{}}, SortIdx{{}}}}(F:SortBots{{}})))
      [subsort{{SortBots{{}}, SortIdx{{}}}}()]
{overloads}{shared}
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, inj{{SortVal{{}}, SortExp{{}}}}(arr{{}}(L:SortNum{{}}))), \and{{R}}(\in{{SortIdx{{}}, R}}(X1:SortIdx{{}}, {lookup_index}), \top{{R}}()))),
      \equals{{SortExp{{}}, R}}(get{{}}(X0:SortExp{{}}, X1:SortIdx{{}}), \and{{SortExp{{}}}}(look{{}}(plus{{}}(L:SortNum{{}}, N:SortNum{{}})), \top{{SortExp{{}}}}()))
  ) [label{{}}("array-lookup"), anywhere{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, inj{{SortVal{{}}, SortExp{{}}}}(V:SortVal{{}})), \and{{R}}(\in{{SortIdx{{}}, R}}(X1:SortIdx{{}}, inj{{SortVals{{}}, SortIdx{{}}}}(vals{{}}(inj{{SortNum{{}}, SortVal{{}}}}(N1:SortNum{{}}), vals{{}}(inj{{SortNum{{}}, SortVal{{}}}}(N2:SortNum{{}}), Vs:SortVals{{}})))), \top{{R}}()))),
      \equals{{SortExp{{}}, R}}(get{{}}(X0:SortExp{{}}, X1:SortIdx{{}}), \and{{SortExp{{}}}}(get{{}}(get{{}}(inj{{SortVal{{}}, SortExp{{}}}}(V:SortVal{{}}), inj{{SortVals{{}}, SortIdx{{}}}}(vals{{}}(inj{{SortNum{{}}, SortVal{{}}}}(N1:SortNum{{}}), inj{{SortBots{{}}, SortVals{{}}}}(dotBots{{}}())))), inj{{SortVals{{}}, SortIdx{{}}}}(vals{{}}(inj{{SortNum{{}}, SortVal{{}}}}(N2:SortNum{{}}), Vs:SortVals{{}}))), \top{{SortExp{{}}}}()))
  ) [label{{}}("array-split"), anywhere{{}}()]
"#
    )
}

/// The one-item index list `a` of [`simple_index_list_text`], an identifier: `ids(a(), dotBots())`
/// (as `SortIds`) where `SortBots` is below `SortIds`, `ids(a(), dotIds())` where it is not, each
/// injected into `SortIdx`.
fn simple_identifier_index(ids_over_bots: bool) -> &'static str {
    if ids_over_bots {
        "inj{SortIds{}, SortIdx{}}(ids{}(a{}(), inj{SortBots{}, SortIds{}}(dotBots{}())))"
    } else {
        "inj{SortIds{}, SortIdx{}}(ids{}(a{}(), dotIds{}()))"
    }
}

/// [`simple_index_list_text`] with SIMPLE's element write in miniature: the free constructors
/// `lv(Exp)` (SIMPLE's `lvalue`) and `loc(Num)`, and the rule `lv(look(N)) => loc(N)` (SIMPLE's
/// `lvalue(lookup(L)) => loc(L)`), so a run from `lv(get(..))` steps only where `get(..)` is
/// `look(..)`.
fn simple_index_list_write_text(ids_over_bots: bool) -> BackendDefinition {
    load(&format!(
        r#"{}
  symbol lv{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol loc{{}}(SortNum{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(lv{{}}(look{{}}(N:SortNum{{}})), \top{{SortExp{{}}}}()),
      \and{{SortExp{{}}}}(loc{{}}(N:SortNum{{}}), \top{{SortExp{{}}}}())) [label{{}}("lookup")]
"#,
        simple_index_list(ids_over_bots)
    ))
}

/// k-rust-a8's ruling of 2026-12-03 on LOOKUPREAD's first leaf: SIMPLE's element write
/// `lvalue(array(2,4)[i])` (the `array.simple` program kink keeps as unknown), against the rule
/// pattern `lookup(L)`, is never decided. On [`simple_index_list_text`], `look(X)` against
/// `get(inj{Val, Exp}(arr(2)), i)`, the index list `i` an identifier list
/// ([`simple_identifier_index`]); on [`simple_index_list_write_text`], the run from `lv` of it.
///
/// The first arguments do not tell the terms apart: the array equation's left side admits
/// `inj{Val, Exp}(arr(2))`. The index lists are injections from `SortIds` and from `SortVals`,
/// which share `SortBots` (simple.md:185, :316), so they are not apart by their sorts. What
/// would set them apart lies under the overloaded `_,_`: the item's sort (`SortId` against
/// `SortVal`) and the list's length, and whether the index list `ids(a, ..)` is a `vals` list
/// is a question of overload-uncovered-arguments (kk:t407). kk:t818-kore-anywhere-apart (7)
/// leaves the pair unruled, and no sentence of the text states the apartness of `get` and
/// `look`. So the match is never a match and never a failure:
///
/// - with no scope, the matcher leaves the pair itself as its remainder;
/// - in a default scope it takes `overload-equal` for overload-uncovered-arguments and is then
///   undecided on the unstated apartness of `get` and `look`, opening no point; the run stops
///   at its start on that unstated fact at the lookup rule, recording no `congruence-apart`;
/// - in a strict scope the matcher opens overload-uncovered-arguments and takes no reading.
///
/// The ruling's "taking no reading and opening no point" holds of kore-anywhere-apart only:
/// the default unknown rests on the overload reading (raised to a8, 2026-12-03).
///
/// The cause is the shared lower sort: the text without `Ids ::= Bottoms` (no `SortBots` below
/// `SortIds`, and `ids(a(), dotIds())` for `i`) has index lists apart by their sorts one level
/// below the root classes, so the pair is decided as TARGETMATCH's is, with no overload reading
/// in the matcher: open on the row's point with no scope, refuted under `congruence-apart` in a
/// default scope (the run is stuck at its start, recording it), the row's point opened and
/// nothing refuted in a strict one. The same apartness by sorts decides `get`'s anywhere
/// equations against that index list in the state's simplification: `inj{SortVals, SortIdx}`
/// against `inj{SortIds, SortIdx}` with no common lower sort shares no element by
/// kk:t401-inj-ctor-distinct (2) (settled; its [ruling.kore] (6)), whatever the lists under
/// the overloaded `_,_`, so no overload reading is asked there: the default run records no
/// overload-uncovered-arguments, and a strict one reaches the lookup rule and stops on the
/// row's point. With the shared lower sort, the strict run stops at its start before the rule
/// is tried, on overload-uncovered-arguments in the state's simplification. (Moved by meaning,
/// OVERREC-2: the text without the shared sort recorded `overload-equal` and its strict run
/// stopped in the simplification, the lift's refutation asking the family's reading where the
/// injections' sorts already settle it.)
#[test]
fn an_overloaded_index_list_sharing_a_lower_sort_leaves_simples_element_write_unknown() {
    const PATTERN: &str = "look{}(X:SortNum{})";
    let subject = |ids_over_bots: bool| {
        format!(
            r#"get{{}}(inj{{SortVal{{}}, SortExp{{}}}}(arr{{}}(\dv{{SortNum{{}}}}("2"))), {})"#,
            simple_identifier_index(ids_over_bots)
        )
    };
    let matching = |definition: &BackendDefinition, subject: &str| {
        match_terms_in_definition(
            MatchMode::Rewrite,
            definition,
            &internal_term(definition, PATTERN),
            &internal_term(definition, subject),
        )
    };
    let kind = |result: &MatchResult| match result {
        MatchResult::Success(_) => "success".to_owned(),
        MatchResult::Failed(_) => "failed".to_owned(),
        MatchResult::Undecided(reason) => format!("undecided {reason:?}"),
        MatchResult::Indeterminate { remainder, .. } => {
            format!("indeterminate, {} remainder pairs", remainder.len())
        }
    };

    let shared = simple_index_list_text(true);
    let leaf = subject(true);
    // Re-recorded (OVERREC-4C, k-rust-a8's rulings Q38b, Q43c of 2026-12-04): the overloaded
    // `_,_`'s steps are written as kompile writes them, so whether the index list is a `vals`
    // list reads no overload row, and what is left is the unstated apartness of `get` and
    // `look`: undecided in every scope, taking no reading and opening no point, as the ruling
    // on LOOKUPREAD's first leaf states (before, the default scope took overload-equal and the
    // strict one opened the family's row).
    // Re-recorded (OVLCLEAN, k-rust-a8's criterion of 2026-12-04, its move toward undecided
    // accepted as sound): the family of `_,_` is not clean here, since `get` heads the array-split
    // equation and the member `vals` occurs under it there, where `get` (declaring
    // `injective{}()`) may be injective. So whether the index list is a `vals` list is no longer
    // read through the family's steps: in every scope the matcher leaves the one pair as its
    // remainder, and a scope opens overload-uncovered-arguments taking no reading, in both modes
    // (before, it was undecided on the unstated apartness of `get` and `look`, opening no
    // point). Still never a match and never a failure.
    // TODO: `get` heads the array-split equation, so kk:t493's default (unless-equated) states
    // nothing of its injectivity. Under that default the family is clean, and the pair could
    // later be decided with kk:t493 recorded.
    let unscoped = matching(&shared, &leaf);
    assert!(
        matches!(&unscoped, MatchResult::Indeterminate { remainder, .. } if remainder.len() == 1),
        "{}",
        kind(&unscoped)
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let scope = ReadingScope::enter(mode);
        let result = matching(&shared, &leaf);
        assert!(
            matches!(&result, MatchResult::Indeterminate { remainder, .. } if remainder.len() == 1),
            "{mode:?}: {}",
            kind(&result)
        );
        assert_eq!(
            (scope.readings(), scope.opened()),
            (
                Vec::new(),
                Some(OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS.into())
            ),
            "{mode:?}"
        );
    }

    let apart = simple_index_list_text(false);
    let decided = subject(false);
    let open = matching(&apart, &decided);
    assert!(
        crate::support::open_on_anywhere_row(&open),
        "{}",
        kind(&open)
    );
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let refuted = matching(&apart, &decided);
        assert!(
            matches!(refuted, MatchResult::Failed(_)),
            "{}",
            kind(&refuted)
        );
        assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let stopped = matching(&apart, &decided);
        assert!(
            !matches!(stopped, MatchResult::Failed(_)),
            "{}",
            kind(&stopped)
        );
        assert_eq!(
            (scope.readings(), scope.opened()),
            (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into()))
        );
    }

    let halts = |leaves: &[ExecutionLeaf]| {
        leaves
            .iter()
            .map(|leaf| {
                let halt = match &leaf.halt_reason {
                    HaltReason::Indeterminate(IndeterminateReason::UnstatedFact {
                        rule_id,
                        fact,
                    }) => format!("unstated {rule_id} {fact:?}"),
                    HaltReason::Simplification(
                        k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                    ) => format!("simplification open {points}"),
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                        rule_id,
                        points,
                        ..
                    }) => format!("open {rule_id} {points}"),
                    HaltReason::Stuck => "stuck".to_owned(),
                    _ => "other".to_owned(),
                };
                format!("{halt} {:?}", leaf.readings())
            })
            .collect::<Vec<_>>()
    };
    for ids_over_bots in [true, false] {
        let stepping = simple_index_list_write_text(ids_over_bots);
        let initial = format!("lv{{}}({})", subject(ids_over_bots));
        let start = internal_term(&stepping, &initial);
        let default = run(&stepping, &initial, ReadingMode::Default);
        // Re-recorded (OVLCLEAN, with the scoped matches above): the unclean family's point is
        // asked in the state's simplification, before the lookup rule is tried, and opened with
        // no reading of kk:t407; the run stops at its start there (before, it reached the lookup
        // rule and was left on the unstated apartness of `get` and `look`). The default run
        // still records the covered arguments' reading, a different point.
        let open_in_simplification = |leaf: &ExecutionLeaf| {
            leaf.pattern.term == start
                && matches!(
                    &leaf.halt_reason,
                    HaltReason::Simplification(
                        k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                    ) if *points == OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS
                )
        };
        let unknown = matches!(
            default.as_slice(),
            [leaf] if open_in_simplification(leaf)
                && !leaf.readings().contains(&OVERLOAD_EQUAL)
                && !leaf.readings().contains(&crate::support::CONGRUENCE_APART)
        );
        let refuted = matches!(
            default.as_slice(),
            [leaf] if leaf.pattern.term == start
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings().contains(&crate::support::CONGRUENCE_APART)
                && !leaf.readings().contains(&OVERLOAD_EQUAL)
        );
        assert!(
            if ids_over_bots { unknown } else { refuted },
            "{ids_over_bots}: {:?}",
            halts(&default)
        );
        let strict = run(&stepping, &initial, ReadingMode::Strict);
        let at_rule = matches!(
            strict.as_slice(),
            [leaf] if leaf.pattern.term == start
                && matches!(
                    &leaf.halt_reason,
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint { rule_id, points, .. })
                        if rule_id == "lookup" && *points == OpenPoint::KORE_ANYWHERE_APART
                )
                && leaf.readings().is_empty()
        );
        // Re-recorded (OVERREC-4C): with the shared sort the strict run no longer stops at its
        // start on the family's row; it reaches the lookup rule and is left on the unstated
        // apartness, taking nothing.
        // Re-recorded again (OVLCLEAN): the strict run stops at its start in the state's
        // simplification on overload-uncovered-arguments, as the default run does, taking
        // nothing.
        let unstated_at_rule = matches!(
            strict.as_slice(),
            [leaf] if open_in_simplification(leaf) && leaf.readings().is_empty()
        );
        assert!(
            if ids_over_bots {
                unstated_at_rule
            } else {
                at_rule
            },
            "{ids_over_bots}: {:?}",
            halts(&strict)
        );
    }
}

/// A sort `SortBot` below both `SortId` and `SortVal` of [`simple_array_access_text`] (SIMPLE's
/// `Bottoms`, below both `Ids` and `Vals`).
const COMMON_LOWER_SORT: &str = r#"
  sort SortBot{} []
  axiom{R} \exists{R}(V:SortId{}, \equals{SortId{}, R}(V:SortId{}, inj{SortBot{}, SortId{}}(F:SortBot{})))
      [subsort{SortBot{}, SortId{}}()]
  axiom{R} \exists{R}(V:SortVal{}, \equals{SortVal{}, R}(V:SortVal{}, inj{SortBot{}, SortVal{}}(F:SortBot{})))
      [subsort{SortBot{}, SortVal{}}()]
"#;

/// The production `r(Exp, Exp)` of `SortExp`, carrying `idem{}()` and neither `function{}()` nor
/// `constructor{}()`, at the root of the left side of the anywhere equation `r(A, B) = look(0)`,
/// which puts it in `get`'s class of [`simple_array_access_text`].
const IDEM_MEMBER: &str = r#"
  symbol r{}(SortExp{}, SortExp{}) : SortExp{} [anywhere{}(), functional{}(), idem{}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, A:SortExp{}), \and{R}(\in{SortExp{}, R}(X1:SortExp{}, B:SortExp{}), \top{R}()))),
      \equals{SortExp{}, R}(r{}(X0:SortExp{}, X1:SortExp{}), \and{SortExp{}}(look{}(\dv{SortNum{}}("0")), \top{SortExp{}}()))
  ) [label{}("r-look"), anywhere{}()]
"#;

/// k-rust-a8's ruling Q3 (2026-12-03) on kk:t818-kore-anywhere-apart (7): an injection
/// `inj{S', S}(x)` is apart from every term of an anywhere production's class under
/// `congruence-apart` where no anywhere side's class holds the injection's head or is unbounded
/// and kk:t401-inj-ctor-distinct's argument holds of every member of the class at `S'`, the
/// member's `anywhere{}()` set aside. The decision rests on `congruence-apart` and on t401
/// together. t401 is settled and the registry names no row of it, so the run records
/// `congruence-apart` alone; what t401 rests on is its (6): the at-least-one value of a term
/// built without a partial function (its reason (2), which kk:t818 (4) gives an anywhere
/// production by its written functional axiom), and the reading of "F is of sort Foo" as the
/// sort of the term.
///
/// On [`simple_array_access_text`], `look(X)` against `get(inj{Id, Exp}(a()), I)`, SIMPLE's
/// `a[i]` with `a` an identifier: the subject's one form is `(get, {inj from Id}, ..)`. The
/// equations' left sides do not admit it at the first argument by the sort route (an injection
/// from `SortVal` against one from `SortId`, sorts with no common subsort); the split
/// equation's right side does not admit it by Q3 (its first argument is in `get`'s class
/// `{get, look}`, both members of `SortExp` in t401's scope at `SortId`, `get` but for its
/// `anywhere{}()`). So the default refutes recording `congruence-apart`, and strict opens the
/// row's point, as for disjoint root classes.
///
/// With `get` written without its functional axiom ([`GET_VALUE_PRODUCTION`]), t401's reason (2)
/// for `get`'s term rests on kk:t491-anywhere-production-value's `is-value` (k-rust-a8's ruling
/// of 2026-12-03): the default records it beside `congruence-apart`, strict stops at the row's
/// point, and strict granted `congruence-apart` by name stops at `anywhere-production-value`;
/// with the axiom written, that named run refutes on `congruence-apart` alone. Written with
/// `function{}()` beside the marker ([`GET_VALUE_PRODUCTION_WITH_FUNCTION`]), `get` fails t401's
/// test as written ([ruling.kore] (4)), and the apartness is unstated in every mode, nothing read
/// or opened. With `get` written `functional{}()` alone ([`GET_FUNCTIONAL_ALONE`],
/// k-rust-a8's ruling Q2 of 2026-12-03), reason (2) rests on kk:t397-functional-attribute-alone's
/// `functional-axiom` instead: the default records it beside `congruence-apart`, strict stops
/// first at `functional-attribute-meaning` (classifying `get`'s head asks it) and the match at
/// the row's point, and strict granted `congruence-apart` by name stops at
/// `functional-attribute-meaning`.
///
/// The contrasts, each differing from the text in sentences added:
/// - a sort below both `SortId` and `SortVal` ([`COMMON_LOWER_SORT`], SIMPLE's `Bottoms`): the
///   array equation's left side admits the subject by the sorts, which no longer separate the
///   two injections, so the forms meet `look`'s; nothing decides the pair, and its apartness is
///   unstated (`get` against `look`) in every mode, no reading taken and no point opened;
/// - an unbounded class (a collapse side, [`COLLAPSE_LEFT`]) and a member carrying `idem{}()`
///   ([`IDEM_MEMBER`]), t401 (5)'s exclusion, which also leaves the class without bound
///   (kk:t818 (7)): the apartness is unstated (`get` against `look`) in every mode, no reading
///   taken and no point opened. An overloaded member or one carrying `unit{}()` leaves the class
///   without bound in the same way (`definition::anywhere_side_root`).
#[test]
fn an_injection_is_apart_from_an_anywhere_class_by_congruence_apart_and_t401() {
    use k_rust_backend::matching::{MissingFact, UndecidedReason};
    use k_rust_backend::term::head::UnvaluedHead;
    const PATTERN: &str = "look{}(X:SortNum{})";
    const SUBJECT: &str = "get{}(inj{SortId{}, SortExp{}}(a{}()), I:SortIdx{})";
    let matching = |definition: &BackendDefinition| {
        match_terms_in_definition(
            MatchMode::Rewrite,
            definition,
            &internal_term(definition, PATTERN),
            &internal_term(definition, SUBJECT),
        )
    };
    let decided = simple_array_access_text();
    assert!(
        crate::support::open_on_anywhere_row(&matching(&decided)),
        "{:?}",
        matching(&decided)
    );
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let refuted = matching(&decided);
        assert!(matches!(refuted, MatchResult::Failed(_)), "{refuted:?}");
        assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let stopped = matching(&decided);
        assert!(!matches!(stopped, MatchResult::Failed(_)), "{stopped:?}");
        assert_eq!(
            (scope.readings(), scope.opened()),
            (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into()))
        );
    }

    // `get` with no written functional axiom (`GET_VALUE_PRODUCTION`): t401's reason (2) for
    // `get`'s term is kk:t491-anywhere-production-value's `is-value`, so the refutation rests on
    // it beside `congruence-apart`. Strict stops at the row's point; granted `congruence-apart`
    // by name, it stops at kk:t491's, the one reading left that the decision needs.
    let production_value = k_rust_backend::open_point::ParameterReading {
        parameter: "anywhere-production-value",
        reading: "is-value",
    };
    let unwritten = load(&simple_array_access(GET_VALUE_PRODUCTION));
    assert!(
        unwritten.load_readings().contains(&production_value),
        "{:?}",
        unwritten.load_readings()
    );
    assert!(
        crate::support::open_on_anywhere_row(&matching(&unwritten)),
        "{:?}",
        matching(&unwritten)
    );
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let refuted = matching(&unwritten);
        assert!(matches!(refuted, MatchResult::Failed(_)), "{refuted:?}");
        assert_eq!(
            scope.readings(),
            [production_value, crate::support::CONGRUENCE_APART]
        );
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let stopped = matching(&unwritten);
        assert!(
            matches!(
                stopped,
                MatchResult::Undecided(UndecidedReason::ReadingPair(point))
                    if point == OpenPoint::KORE_ANYWHERE_APART
            ),
            "{stopped:?}"
        );
        assert_eq!(
            (scope.readings(), scope.opened()),
            (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into()))
        );
    }
    {
        let scope = ReadingScope::enter_named(
            ReadingMode::Strict,
            k_rust_backend::open_point::NamedReadings::from_ids(&[
                "kk:t818-kore-anywhere-apart#congruence-apart",
            ])
            .expect("the reading id resolves"),
        );
        let stopped = matching(&unwritten);
        assert!(
            matches!(
                stopped,
                MatchResult::Undecided(UndecidedReason::ReadingPair(point))
                    if point == OpenPoint::ANYWHERE_PRODUCTION_VALUE
            ),
            "{stopped:?}"
        );
        assert_eq!(
            scope.opened(),
            Some(OpenPoint::ANYWHERE_PRODUCTION_VALUE.into())
        );
        assert!(!scope.readings().contains(&production_value));
    }
    // The contrast with the written functional axiom, granted the same: it rests on
    // `congruence-apart` alone, so the named run refutes, recording that reading only.
    {
        let scope = ReadingScope::enter_named(
            ReadingMode::Strict,
            k_rust_backend::open_point::NamedReadings::from_ids(&[
                "kk:t818-kore-anywhere-apart#congruence-apart",
            ])
            .expect("the reading id resolves"),
        );
        let refuted = matching(&decided);
        assert!(matches!(refuted, MatchResult::Failed(_)), "{refuted:?}");
        assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
    }

    // `get` written `function{}()` beside `value-production{}()`: kk:t401's scope test is read
    // from the written text alone ([ruling.kore] (4), k-rust-a8's ruling of 2026-12-03), and it
    // leaves out every symbol written `function{}()`, so `get` passes it at no sort and the class
    // gives the injection no source. Nothing decides the pair: its apartness is unstated (`get`
    // against `look`) in every mode, no reading taken and no point opened. The cause is the
    // written `function{}()` alone: `GET_VALUE_PRODUCTION`, which differs only in it, refutes
    // above. Moved: decision A read the pair as no function here too, and the default refuted
    // recording `is-value` beside `congruence-apart`.
    let with_function = load(&simple_array_access(GET_VALUE_PRODUCTION_WITH_FUNCTION));
    for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
        let scope = mode.map(ReadingScope::enter);
        let result = matching(&with_function);
        assert!(
            matches!(
                &result,
                MatchResult::Undecided(UndecidedReason::UnstatedFact(MissingFact::Apartness {
                    head,
                    ground: UnvaluedHead::UnstatedAnywhereApartness,
                    constructor,
                })) if &**head == "get" && &**constructor == "look"
            ),
            "with function {mode:?}: {result:?}"
        );
        if let Some(scope) = scope {
            assert_eq!(
                (scope.readings(), scope.opened()),
                (Vec::new(), None),
                "with function {mode:?}"
            );
        }
    }

    // `get` written `functional{}()` alone, no axiom (k-rust-a8's ruling Q2 of 2026-12-03):
    // t401's reason (2) for `get`'s term is kk:t397-functional-attribute-alone's
    // `functional-axiom`, so the default refutes recording it beside `congruence-apart`, and a
    // strict run granted `congruence-apart` by name stops at kk:t397's point, the one reading
    // left that the decision needs. It differs from the decided text only in the axiom.
    let functional_axiom = k_rust_backend::open_point::ParameterReading {
        parameter: "functional-attribute-meaning",
        reading: "functional-axiom",
    };
    let functional_alone = load(&simple_array_access(GET_FUNCTIONAL_ALONE));
    assert!(
        crate::support::open_on_anywhere_row(&matching(&functional_alone)),
        "{:?}",
        matching(&functional_alone)
    );
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let refuted = matching(&functional_alone);
        assert!(matches!(refuted, MatchResult::Failed(_)), "{refuted:?}");
        assert_eq!(
            scope.readings(),
            [functional_axiom, crate::support::CONGRUENCE_APART]
        );
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let stopped = matching(&functional_alone);
        assert!(
            matches!(
                stopped,
                MatchResult::Undecided(UndecidedReason::ReadingPair(point))
                    if point == OpenPoint::KORE_ANYWHERE_APART
            ),
            "{stopped:?}"
        );
        // The scope's stop is kk:t397's: classifying `get`'s head asks whether its normal forms
        // are rigid, which rests on `functional-axiom` alone (`has_rigid_normal_forms`), before
        // the match reaches the row; the head read open, the match itself then stops at the
        // row's point.
        assert_eq!(
            (scope.readings(), scope.opened()),
            (
                Vec::new(),
                Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
            )
        );
    }
    {
        let scope = ReadingScope::enter_named(
            ReadingMode::Strict,
            k_rust_backend::open_point::NamedReadings::from_ids(&[
                "kk:t818-kore-anywhere-apart#congruence-apart",
            ])
            .expect("the reading id resolves"),
        );
        let stopped = matching(&functional_alone);
        assert!(
            matches!(
                stopped,
                MatchResult::Undecided(UndecidedReason::ReadingPair(point))
                    if point == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
            ),
            "{stopped:?}"
        );
        assert_eq!(
            scope.opened(),
            Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
        );
        assert!(!scope.readings().contains(&functional_axiom));
    }

    for (name, added) in [
        ("common lower sort", COMMON_LOWER_SORT),
        ("collapse", COLLAPSE_LEFT),
        ("idem", IDEM_MEMBER),
    ] {
        let contrast = load(&format!(
            "{}{added}",
            simple_array_access(GET_WITH_FUNCTIONAL_AXIOM)
        ));
        for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
            let scope = mode.map(ReadingScope::enter);
            let result = matching(&contrast);
            assert!(
                matches!(
                    &result,
                    MatchResult::Undecided(UndecidedReason::UnstatedFact(MissingFact::Apartness {
                        head,
                        ground: UnvaluedHead::UnstatedAnywhereApartness,
                        constructor,
                    })) if &**head == "get" && &**constructor == "look"
                ),
                "{name} {mode:?}: {result:?}"
            );
            if let Some(scope) = scope {
                assert_eq!(
                    (scope.readings(), scope.opened()),
                    (Vec::new(), None),
                    "{name} {mode:?}"
                );
            }
        }
    }
}

/// SIMPLE's array access in the shape krust's frontend writes it, with the declaration
/// attributes `idx_attributes` on `idx(Exp, Int)`: the anywhere equations
/// `idx(call(V), N) = idx(V, N)` (both sides rooted at `idx`, as `V[N1, N2, Vs] =
/// V[N1][N2, Vs]` is) and `idx(arr(L), N) = lookup(L +Int N)` (`array(L, _)[N] =>
/// lookup(L +Int N)`, the hooked function `+Int` below the right side's root), each with its
/// arguments bound by `\in` and no requires clause. `arr`, `lookup` and `call` (`_(_)`, the
/// free constructor) are constructors of `SortExp`. The sentences `idx_value` follow `idx`'s
/// declaration: [`IDX_FUNCTIONAL_AXIOM`], or none, and then no sentence states `idx`'s one value.
fn frontend_array_access_text(idx_attributes: &str, idx_value: &str) -> BackendDefinition {
    load(&format!(
        r#"
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortExp{{}} []
  hooked-symbol plusInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
  symbol arr{{}}(SortInt{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol lookup{{}}(SortInt{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol call{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol done{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol idx{{}}(SortExp{{}}, SortInt{{}}) : SortExp{{}} [{idx_attributes}]
  {idx_value}
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, call{{}}(V:SortExp{{}})), \and{{R}}(\in{{SortInt{{}}, R}}(X1:SortInt{{}}, N:SortInt{{}}), \top{{R}}()))),
      \equals{{SortExp{{}}, R}}(idx{{}}(X0:SortExp{{}}, X1:SortInt{{}}), \and{{SortExp{{}}}}(idx{{}}(V:SortExp{{}}, N:SortInt{{}}), \top{{SortExp{{}}}}()))
  ) [label{{}}("idx-call"), anywhere{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, arr{{}}(L:SortInt{{}})), \and{{R}}(\in{{SortInt{{}}, R}}(X1:SortInt{{}}, N:SortInt{{}}), \top{{R}}()))),
      \equals{{SortExp{{}}, R}}(idx{{}}(X0:SortExp{{}}, X1:SortInt{{}}), \and{{SortExp{{}}}}(lookup{{}}(plusInt{{}}(L:SortInt{{}}, N:SortInt{{}})), \top{{SortExp{{}}}}()))
  ) [label{{}}("idx-lookup"), anywhere{{}}()]
"#
    ))
}

/// `idx`'s functional axiom, which krust's frontend writes beside `anywhere{}()` and
/// `functional{}()` for an anywhere base head (kk:t491-anywhere-production-value#is-value,
/// docs/compatibility.md "value-production").
const IDX_FUNCTIONAL_AXIOM: &str = r#"axiom{R} \exists{R}(V:SortExp{}, \equals{SortExp{}, R}(V:SortExp{}, idx{}(X:SortExp{}, N:SortInt{}))) []"#;

/// What `call(X)` against `idx(done(), 5)` gives on one writing of `idx`.
enum IdxPair {
    /// The row decides it: open on its point with no scope, refuted in a default scope recording
    /// these readings, the point opened and nothing refuted in a strict one.
    Production(&'static [ParameterReading]),
    /// Nothing decides it: the apartness of `idx` and `call` is unstated in every mode, nothing
    /// read or opened.
    Unstated,
    /// `idx` is a partial function: its application is the match's one remainder in every mode,
    /// nothing read or opened.
    FunctionRemainder,
}

/// SIMPLE's array access, on [`frontend_array_access_text`], in the forms a text writes `idx`,
/// kk:t818-kore-anywhere-apart's scope reading a written `function{}()` as written (a8,
/// 2026-12-03, which retired decision A once the frontend writes the functional sentence):
///
/// - `[anywhere{}(), functional{}()]` with [`IDX_FUNCTIONAL_AXIOM`], the form krust's frontend
///   writes for kompiled SIMPLE's `_[_]`: its class of side roots is `idx` and `lookup` ((7)'s
///   `R`, the function `+Int` below a root bearing on no root head), every side bounding it, and
///   `call` is outside it, so the row decides the pair, refuted under `congruence-apart` alone.
///   Kompiled SIMPLE's answer does not move with the retirement.
/// - `[anywhere{}(), function{}(), value-production{}()]`, the pair a hand-written text may still
///   write: the role reads a value production (no partial function, unlike the writing after),
///   but the scope reads the written `function{}()`, so `idx` bounds no class and the row does
///   not speak of it. Nothing decides the pair: sound, and incomplete, where decision A refuted
///   it. Moved: decision A's pin refuted it under `congruence-apart`.
/// - `[anywhere{}(), function{}()]`: a function for its role and the scope alike, its value
///   fixed by its equations, so the match leaves its application as its one remainder.
#[test]
fn a_written_function_beside_value_production_is_a_function_in_kk_t818_scope() {
    use k_rust_backend::matching::{MissingFact, UndecidedReason};
    use k_rust_backend::term::head::UnvaluedHead;
    const SUBJECT: &str = r#"idx{}(done{}(), \dv{SortInt{}}("5"))"#;
    for (attributes, idx_value, expected) in [
        (
            "anywhere{}(), functional{}()",
            IDX_FUNCTIONAL_AXIOM,
            IdxPair::Production(&[crate::support::CONGRUENCE_APART]),
        ),
        (
            "anywhere{}(), function{}(), value-production{}()",
            "",
            IdxPair::Unstated,
        ),
        ("anywhere{}(), function{}()", "", IdxPair::FunctionRemainder),
    ] {
        let definition = frontend_array_access_text(attributes, idx_value);
        let matching = |pattern: &str, subject: &str| {
            match_terms_in_definition(
                MatchMode::Rewrite,
                &definition,
                &internal_term(&definition, pattern),
                &internal_term(&definition, subject),
            )
        };
        let readings = match expected {
            IdxPair::Production(readings) => readings,
            IdxPair::Unstated | IdxPair::FunctionRemainder => {
                // Neither is decided by any reading: no mode refutes it, reads or opens anything.
                let to_idx = |term: &k_rust_backend::term::Term| {
                    matches!(
                        term.kind(),
                        k_rust_backend::term::TermKind::Application { symbol, .. }
                            if &*symbol.name == "idx" && symbol.attributes.is_partial_function()
                    )
                };
                for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
                    let scope = mode.map(ReadingScope::enter);
                    let result = matching("call{}(X:SortExp{})", SUBJECT);
                    let found = match expected {
                        IdxPair::Unstated => matches!(
                            &result,
                            MatchResult::Undecided(UndecidedReason::UnstatedFact(
                                MissingFact::Apartness {
                                    head,
                                    ground: UnvaluedHead::UnstatedAnywhereApartness,
                                    constructor,
                                }
                            )) if &**head == "idx" && &**constructor == "call"
                        ),
                        _ => matches!(
                            &result,
                            MatchResult::Indeterminate { remainder, .. }
                                if remainder.len() == 1 && to_idx(&remainder[0].1)
                        ),
                    };
                    assert!(found, "{attributes} {mode:?}: {result:?}");
                    if let Some(scope) = scope {
                        assert_eq!(
                            (scope.readings(), scope.opened()),
                            (Vec::new(), None),
                            "{attributes} {mode:?}"
                        );
                    }
                }
                continue;
            }
        };
        let open = matching("call{}(X:SortExp{})", SUBJECT);
        assert!(
            crate::support::open_on_anywhere_row(&open),
            "{attributes}: {open:?}"
        );
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let refuted = matching("call{}(X:SortExp{})", SUBJECT);
            assert!(
                matches!(refuted, MatchResult::Failed(_)),
                "{attributes}: {refuted:?}"
            );
            assert_eq!(scope.readings(), readings, "{attributes}");
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let stopped = matching("call{}(X:SortExp{})", SUBJECT);
            assert!(
                !matches!(stopped, MatchResult::Failed(_)),
                "{attributes}: {stopped:?}"
            );
            assert_eq!(
                (scope.readings(), scope.opened()),
                (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into())),
                "{attributes}"
            );
        }
    }
}

/// The production `p(Exp, Exp)` of `SortExp`, carrying neither `function{}()` nor
/// `constructor{}()`, under the collapse equation `p(X, Y) = X`, carrying the axiom attribute
/// `anywhere{}()`, in the form kompile writes for an anywhere rule.
const COLLAPSE_LEFT: &str = r#"
  symbol p{}(SortExp{}, SortExp{}) : SortExp{} [anywhere{}(), functional{}()]
  axiom{R} \exists{R}(V:SortExp{}, \equals{SortExp{}, R}(V:SortExp{}, p{}(X:SortExp{}, Y:SortExp{}))) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, A:SortExp{}), \and{R}(\in{SortExp{}, R}(X1:SortExp{}, B:SortExp{}), \top{R}()))),
      \equals{SortExp{}, R}(p{}(X0:SortExp{}, X1:SortExp{}), \and{SortExp{}}(A:SortExp{}, \top{SortExp{}}()))
  ) [label{}("p-left"), anywhere{}()]
"#;

/// The second collapse equation of `p` ([`COLLAPSE_LEFT`]), `p(X, Y) = Y`.
const COLLAPSE_RIGHT: &str = r#"
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, A:SortExp{}), \and{R}(\in{SortExp{}, R}(X1:SortExp{}, B:SortExp{}), \top{R}()))),
      \equals{SortExp{}, R}(p{}(X0:SortExp{}, X1:SortExp{}), \and{SortExp{}}(B:SortExp{}, \top{SortExp{}}()))
  ) [label{}("p-right"), anywhere{}()]
"#;

/// kk:t818-kore-anywhere-apart (7)'s root-head closure `R` under a side that is a bare variable
/// (k-rust-a8's ruling of 2026-12-02, scope by root-head closures, INTEG8REG-2): such a side
/// may be any term of its sort, so `R` is unbounded ((7): "a variable side ... unbounded"), the
/// equation relates every root to its other side's, and no class of side roots is bounded. On
/// [`anywhere_root_classes_text`] with `get(arr(L), N) = look(plus(L, N))`, whose class
/// `{get, look, g, go}` is bounded, the normal form `get(done(), 5)` against the free
/// constructor `done()` is decided by the row (open on it with no scope, refuted under
/// `congruence-apart`). The texts below differ from it only in collapse equations of the
/// production `p`:
///
/// - With `p(X, Y) = X` ([`COLLAPSE_LEFT`]), `done()` is `p(done(), Y)` for every `Y`, so `R`
///   of `done()` and of `get(done(), 5)` both reach `p`, whose other side is any term: the
///   classes are not bounded, the pair is outside (7)'s scope, and it is undecided for the
///   unstated apartness (`UnstatedAnywhereApartness`, naming `get` and `done`) in every mode,
///   no reading recorded and no point opened. Before the fix the variable side left only `p`'s
///   own class without bound, `done` stayed outside every class, and the row refuted the pair.
/// - With `p(X, Y) = Y` beside it ([`COLLAPSE_RIGHT`]) the congruence relates any two terms
///   (`done() = p(done(), get(done(), 5)) = get(done(), 5)`): undecided in every mode as well,
///   no reading recorded and no point opened, the pair left as the match's one remainder.
/// - `p(c(), go(c()))` against `done()` under either: `p`'s equations apply at its root, so the
///   pair is the match's one remainder, never refuted, though `p`'s equations apply no function.
#[test]
fn a_collapse_equation_leaves_every_anywhere_root_class_without_bound() {
    use k_rust_backend::matching::{MissingFact, UndecidedReason};
    use k_rust_backend::term::head::UnvaluedHead;
    const SUBJECT: &str = r#"get{}(done{}(), \dv{SortNum{}}("5"))"#;
    const COLLAPSED: &str = "p{}(c{}(), go{}(c{}()))";
    const RIGHT: &str = r"look{}(plus{}(L:SortNum{}, N:SortNum{}))";
    let unstated = |result: &MatchResult| {
        matches!(
            result,
            MatchResult::Undecided(UndecidedReason::UnstatedFact(MissingFact::Apartness {
                head,
                ground: UnvaluedHead::UnstatedAnywhereApartness,
                constructor,
            })) if &**head == "get" && &**constructor == "done"
        )
    };
    let remainder_rooted_at = |result: &MatchResult, root: &str| {
        matches!(
            result,
            MatchResult::Indeterminate { remainder, .. }
                if remainder.len() == 1 && matches!(
                    remainder[0].1.kind(),
                    k_rust_backend::term::TermKind::Application { symbol, .. }
                        if &*symbol.name == root
                )
        )
    };
    for (both, extra) in [
        (None, String::new()),
        (Some(false), COLLAPSE_LEFT.to_owned()),
        (Some(true), format!("{COLLAPSE_LEFT}{COLLAPSE_RIGHT}")),
    ] {
        let definition = anywhere_root_classes_text_with(RIGHT, r"\top{R}()", &extra);
        let matching = |subject: &str| {
            match_terms_in_definition(
                MatchMode::Rewrite,
                &definition,
                &internal_term(&definition, "done{}()"),
                &internal_term(&definition, subject),
            )
        };
        let Some(both) = both else {
            let open = matching(SUBJECT);
            assert!(crate::support::open_on_anywhere_row(&open), "{open:?}");
            let scope = ReadingScope::enter(ReadingMode::Default);
            let refuted = matching(SUBJECT);
            assert!(matches!(refuted, MatchResult::Failed(_)), "{refuted:?}");
            assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
            continue;
        };
        for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
            let scope = mode.map(ReadingScope::enter);
            let result = matching(SUBJECT);
            assert!(
                if both {
                    remainder_rooted_at(&result, "get")
                } else {
                    unstated(&result)
                },
                "{both} {mode:?}: {result:?}"
            );
            let collapsed = matching(COLLAPSED);
            assert!(
                remainder_rooted_at(&collapsed, "p"),
                "{both} {mode:?}: {collapsed:?}"
            );
            if let Some(scope) = scope {
                assert_eq!(
                    (scope.readings(), scope.opened()),
                    (Vec::new(), None),
                    "{both} {mode:?}"
                );
            }
        }
    }
}

/// [`overload_family_text`] closed under meets, with the hooked sort `SortNum`, the function
/// `lookup(Num)`, the symbol `pair(Num, Num)` declared `comm{}()` and neither `function{}()`
/// nor `constructor{}()`, and the production `wrapE(Num)` of `SortExp`, which carries neither
/// `function{}()` nor `constructor{}()` and heads the equation `wrapE(0) = wrapE(argument)`
/// carrying the axiom attribute `anywhere{}()`, with no requires clause. The texts differ only
/// in `argument`; each declares every symbol, so whether the equation is one
/// kk:t818-kore-anywhere-apart's readings speak of (its (7)) turns on what `argument` applies.
/// `wrapE` is of `SortExp`, the sort of the family's constructor `m`, so the two may clash.
fn anywhere_production_of_exp_to(argument: &str) -> BackendDefinition {
    overload_family_text_with(
        true,
        &format!(
            r#"
  hooked-sort SortNum{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  symbol lookup{{}}(SortNum{{}}) : SortNum{{}} [function{{}}(), functional{{}}()]
  symbol pair{{}}(SortNum{{}}, SortNum{{}}) : SortNum{{}} [comm{{}}(), functional{{}}()]
  symbol wrapE{{}}(SortNum{{}}) : SortExp{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, wrapE{{}}(X:SortNum{{}}))) []
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortNum{{}}, R}}(X0:SortNum{{}}, \dv{{SortNum{{}}}}("0")), \top{{R}}())),
      \equals{{SortExp{{}}, R}}(wrapE{{}}(X0:SortNum{{}}), \and{{SortExp{{}}}}(wrapE{{}}({argument}), \top{{SortExp{{}}}}()))
  ) [label{{}}("collapse"), anywhere{{}}()]
"#
        ),
    )
}

/// The scope of kk:t818-kore-anywhere-apart's row, by its (7) as k-rust-a8 ruled it on
/// 2026-12-01: its symbols are the anywhere symbol, the sort's constructors and domain values,
/// with no assoc, comm, idem, unit or overload attribute. The pair `done()` against the normal
/// form `wrapE(5)` ([`anywhere_production_of_exp_to`]) on texts differing only in the right
/// side of `wrapE`'s anywhere equation:
///
/// - `wrapE(1)`, a domain value: in the scope; the row decides the pair (open on its point with
///   no scope, refuted under `congruence-apart` in a default scope).
/// - `wrapE(lookup(1))`, a function's application below the root: outside (7)'s words, but
///   in the scope by k-rust-a8's ruling of 2026-12-02 (scope by root-head closures): both
///   sides are rooted at `wrapE`, so the congruence relates `wrapE` terms to `wrapE` terms
///   alone whatever `lookup` computes, and `done` is outside that class.
/// - `wrapE(pair(1, 2))`, a `comm{}()` symbol's below the root: outside (7)'s words, but in the
///   scope by a8 2026-12-02 Q2: an algebraic symbol below a side's root bears on no root head,
///   as a function there does not, so `wrapE`'s class is `wrapE` alone. Before Q2 it was out of
///   the scope (unstated).
///
/// Out of the scope the match would be undecided for the unstated apartness of `wrapE` and
/// `done` (`UnstatedAnywhereApartness`), in every mode, with no reading recorded and no point
/// opened; [`anywhere_root_classes_decide_the_scope_of_kk_t818_against_a_constructor`] and
/// [`an_algebraic_root_keeps_or_loses_its_head_in_kk_t818_scope`] pin that contrast.
///
/// Inside the scope, the family's constructor `m` against the same normal form is out of it too:
/// (7) leaves symbols named by an overload attribute out, and kk:t407-overload-uncovered's
/// readings do not reach a production with anywhere rules (kk:t228-ctor-distinct (4)), so the
/// match is undecided by the same unstated fact, naming `m`, with no reading recorded; the
/// contrast is `done()`, which reads the row on the same text.
#[test]
fn kk_t818_scope_takes_domain_values_and_symbols_below_the_root_but_not_overloaded_constructors() {
    let unstated = |result: &MatchResult, constructor_name: &str| {
        matches!(
            result,
            MatchResult::Undecided(k_rust_backend::matching::UndecidedReason::UnstatedFact(
                k_rust_backend::matching::MissingFact::Apartness {
                    head,
                    ground: k_rust_backend::term::head::UnvaluedHead::UnstatedAnywhereApartness,
                    constructor,
                }
            )) if &**head == "wrapE" && &**constructor == constructor_name
        )
    };
    const SUBJECT: &str = r#"wrapE{}(\dv{SortNum{}}("5"))"#;
    const OVERLOADED: &str = "m{}(X:SortInt{}, Y:SortInt{})";
    for argument in [
        r#"\dv{SortNum{}}("1")"#,
        r#"lookup{}(\dv{SortNum{}}("1"))"#,
        r#"pair{}(\dv{SortNum{}}("1"), \dv{SortNum{}}("2"))"#,
    ] {
        let definition = anywhere_production_of_exp_to(argument);
        let matching = |pattern: &str| {
            match_terms_in_definition(
                MatchMode::Rewrite,
                &definition,
                &internal_term(&definition, pattern),
                &internal_term(&definition, SUBJECT),
            )
        };
        let undecided_unread = |pattern: &str, constructor: &str| {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(mode);
                let result = matching(pattern);
                assert!(
                    unstated(&result, constructor),
                    "{argument} {mode:?}: {result:?}"
                );
                assert_eq!(
                    (scope.readings(), scope.opened()),
                    (Vec::new(), None),
                    "{argument} {mode:?}"
                );
            }
            let unscoped = matching(pattern);
            assert!(unstated(&unscoped, constructor), "{argument}: {unscoped:?}");
        };

        let open = matching("done{}()");
        assert!(
            crate::support::open_on_anywhere_row(&open),
            "{argument}: {open:?}"
        );
        let scope = ReadingScope::enter(ReadingMode::Default);
        let refuted = matching("done{}()");
        assert!(
            matches!(refuted, MatchResult::Failed(_)),
            "{argument}: {refuted:?}"
        );
        assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
        drop(scope);
        undecided_unread(OVERLOADED, "m");
    }
}

/// [`overload_family_text`] closed under meets, with the hooked sort `SortNum`, the symbol
/// `s(Exp, Exp)` of `SortExp`, neither `function{}()` nor `constructor{}()`, declared with
/// the attributes `attribute` (empty, or ending in `, `) and stated the law `law`, and the
/// production `h(Num)` of `SortExp`, which carries
/// neither `function{}()` nor `constructor{}()` and heads the equation `h(0) = s(c(), go(c()))`
/// carrying the axiom attribute `anywhere{}()`, with no requires clause: `s` is the right side's
/// root.
fn anywhere_equation_to_algebraic_root(attribute: &str, law: &str) -> BackendDefinition {
    overload_family_text_with(
        true,
        &format!(
            r#"
  hooked-sort SortNum{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  symbol s{{}}(SortExp{{}}, SortExp{{}}) : SortExp{{}} [{attribute}functional{{}}()]
  symbol h{{}}(SortNum{{}}) : SortExp{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, h{{}}(X:SortNum{{}}))) []
  {law}
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortNum{{}}, R}}(X0:SortNum{{}}, \dv{{SortNum{{}}}}("0")), \top{{R}}())),
      \equals{{SortExp{{}}, R}}(h{{}}(X0:SortNum{{}}), \and{{SortExp{{}}}}(s{{}}(c{{}}(), go{{}}(c{{}}())), \top{{SortExp{{}}}}()))
  ) [label{{}}("h-s"), anywhere{{}}()]
"#
        ),
    )
}

/// a8 2026-12-02 Q2 at a side's root, on [`anywhere_equation_to_algebraic_root`]: the free
/// constructor `done()` against the normal form `h(5)` (no equation applies: `5` is not `0`),
/// with `h`'s anywhere equation rooted at `s` on its right side.
///
/// - `s` with `comm{}()` and its law `s(X, Y) = s(Y, X)`, or `assoc{}()` and its law
///   `s(s(X, Y), Z) = s(X, s(Y, Z))`: each law relates `s` terms to `s` terms alone, so `s` keeps
///   its head, `h`'s class is `h` and `s`, `done` is outside it, and kk:t818's row decides the
///   pair: open on its point with no scope, refuted under `congruence-apart` in a default
///   scope, the point opened and nothing refuted in a strict one.
/// - `s` with `idem{}()` and its law `s(X, X) = X`, or with the law `s(X, c()) = X` tagged
///   `unit{}()`: the law relates an `s` term to its argument, which may be any term, so the class
///   has no bound and the pair's apartness is unstated (`UnstatedAnywhereApartness`, naming `h`
///   and `done`) in every mode, with no reading recorded and no point opened.
#[test]
fn an_algebraic_root_keeps_or_loses_its_head_in_kk_t818_scope() {
    use k_rust_backend::matching::{MissingFact, UndecidedReason};
    use k_rust_backend::term::head::UnvaluedHead;
    const SUBJECT: &str = r#"h{}(\dv{SortNum{}}("5"))"#;
    const X: &str = "X:SortExp{}";
    const Y: &str = "Y:SortExp{}";
    const Z: &str = "Z:SortExp{}";
    let law = |attribute: &str, left: String, right: String| {
        format!(r"axiom{{R}} \equals{{SortExp{{}}, R}}({left}, {right}) [{attribute}{{}}()]")
    };
    let s = |left: &str, right: &str| format!("s{{}}({left}, {right})");
    for (attribute, law, keeps_head) in [
        ("comm{}(), ", law("comm", s(X, Y), s(Y, X)), true),
        (
            "assoc{}(), ",
            law("assoc", s(&s(X, Y), Z), s(X, &s(Y, Z))),
            true,
        ),
        ("idem{}(), ", law("idem", s(X, X), X.to_owned()), false),
        ("", law("unit", s(X, "c{}()"), X.to_owned()), false),
    ] {
        let definition = anywhere_equation_to_algebraic_root(attribute, &law);
        let matching = || {
            match_terms_in_definition(
                MatchMode::Rewrite,
                &definition,
                &internal_term(&definition, "done{}()"),
                &internal_term(&definition, SUBJECT),
            )
        };
        if keeps_head {
            let open = matching();
            assert!(
                crate::support::open_on_anywhere_row(&open),
                "{law}: {open:?}"
            );
            {
                let scope = ReadingScope::enter(ReadingMode::Default);
                let refuted = matching();
                assert!(
                    matches!(refuted, MatchResult::Failed(_)),
                    "{law}: {refuted:?}"
                );
                assert_eq!(
                    scope.readings(),
                    [crate::support::CONGRUENCE_APART],
                    "{law}"
                );
            }
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let stopped = matching();
            assert!(
                !matches!(stopped, MatchResult::Failed(_)),
                "{law}: {stopped:?}"
            );
            assert_eq!(
                (scope.readings(), scope.opened()),
                (Vec::new(), Some(OpenPoint::KORE_ANYWHERE_APART.into())),
                "{law}"
            );
        } else {
            for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
                let scope = mode.map(ReadingScope::enter);
                let result = matching();
                assert!(
                    matches!(
                        &result,
                        MatchResult::Undecided(UndecidedReason::UnstatedFact(
                            MissingFact::Apartness {
                                head,
                                ground: UnvaluedHead::UnstatedAnywhereApartness,
                                constructor,
                            }
                        )) if &**head == "h" && &**constructor == "done"
                    ),
                    "{law} {mode:?}: {result:?}"
                );
                if let Some(scope) = scope {
                    assert_eq!(
                        (scope.readings(), scope.opened()),
                        (Vec::new(), None),
                        "{law} {mode:?}"
                    );
                }
            }
        }
    }
}

/// The reading `overload-covered-arguments#overload-equal`.
const COVERED_OVERLOAD_EQUAL: ParameterReading = ParameterReading {
    parameter: "overload-covered-arguments",
    reading: "overload-equal",
};

/// The pattern searches, of states and of paths, of `definition` from `initial` for `target`
/// in `mode`, over `search_type`'s states no deeper than `max_depth`.
fn pattern_searches(
    definition: &BackendDefinition,
    initial: &str,
    target: &str,
    search_type: SearchType,
    max_depth: u64,
    mode: ReadingMode,
) -> (
    k_rust_backend::search::PatternSearchResult,
    k_rust_backend::search::PatternPathSearchResult,
) {
    let pattern = |text: &str| Pattern {
        term: internal_term(definition, text),
        constraints: Vec::new(),
    };
    let options = SearchOptions {
        search_type,
        max_depth,
        reading_mode: mode,
        ..SearchOptions::default()
    };
    (
        k_rust_backend::search::search_pattern(
            definition,
            pattern(initial),
            &pattern(target),
            options.clone(),
        ),
        k_rust_backend::search::search_pattern_paths(
            definition,
            pattern(initial),
            &pattern(target),
            options,
        ),
    )
}

/// Whether `incomplete` is one entry, `subject` undecided at depth 0 naming
/// overload-uncovered-arguments, with no reading recorded: a strict search's stop before its
/// first step.
fn searched_open_at_overload_row(
    incomplete: &[IncompleteSearch],
    subject: &k_rust_backend::term::Term,
) -> bool {
    matches!(
        incomplete,
        [IncompleteSearch::Indeterminate { state, reason }]
            if state.pattern.term == *subject
                && state.depth == 0
                && names_overload_row(reason)
                && state.readings().is_empty()
    )
}

/// The pattern-search twin of the run at `MEET` in
/// `a_lift_refuted_at_uncovered_arguments_follows_the_family_closure`, over the family without
/// `m`, whose load records overload-covered-arguments#overload-equal: a default pattern search,
/// of states or of paths, for `done()` matches the state the step by `lift` reaches, which lists
/// `functional-axiom` and the load's reading, as does the search's record. A strict one takes
/// neither and does not step: it stops at the subject, before its first step, naming
/// overload-uncovered-arguments, and finds no match.
#[test]
fn a_pattern_search_at_a_covered_overload_takes_the_load_reading_as_a_run_does() {
    const MEET: &str = "go{}(r{}(inj{SortInt{}, SortExp{}}(one{}()), one{}()))";
    // The run's twin is over the family whose steps are written at `zero()` only (OVERREC-4C).
    let open = overload_family_text_written(false, false, "");
    assert!(open.load_readings().contains(&COVERED_OVERLOAD_EQUAL));
    let done = internal_term(&open, "done{}()");
    let subject = internal_term(&open, MEET);
    // The matched end `done()`, a constructor term, also records `one-value` (kk:t400 asked at an
    // end, ruling a8; re-recorded).
    let lifted = [ONE_VALUE, FUNCTIONAL_AXIOM, COVERED_OVERLOAD_EQUAL];

    let (states, paths) = pattern_searches(
        &open,
        MEET,
        "done{}()",
        SearchType::Final,
        u64::MAX,
        ReadingMode::Default,
    );
    assert_eq!(states.readings, lifted, "{states:#?}");
    assert!(
        matches!(
            states.matches.as_slice(),
            [found] if found.state.pattern.term == done && found.state.readings() == lifted
        ),
        "{states:#?}"
    );
    assert_eq!(paths.readings, lifted, "{paths:#?}");
    assert!(
        matches!(
            paths.matches.as_slice(),
            [found] if found.witness.pattern.term == done
                && k_rust_backend::diagnostic::parameter_readings(&found.witness.diagnostics)
                    == lifted
        ),
        "{paths:#?}"
    );

    let (states, paths) = pattern_searches(
        &open,
        MEET,
        "done{}()",
        SearchType::Final,
        u64::MAX,
        ReadingMode::Strict,
    );
    assert_eq!(states.readings, [], "{states:#?}");
    assert!(states.matches.is_empty(), "{states:#?}");
    assert!(
        searched_open_at_overload_row(&states.incomplete, &subject),
        "{states:#?}"
    );
    assert_eq!(paths.readings, [], "{paths:#?}");
    assert!(paths.matches.is_empty(), "{paths:#?}");
    assert!(
        searched_open_at_overload_row(&paths.incomplete, &subject),
        "{paths:#?}"
    );
}

/// The matcher's `Clash::OverloadFamily` refutation follows the same split: the left side
/// `q(X, Y)` of an equation, an equation head read in `Evaluate` mode with no evidence of a
/// normal form, against `c()`, a constructor outside the family. That `q(X, Y)` is never `c()`
/// is overload-equal's distinctness at the arguments `q`'s term reduces to. Under the family
/// closed by `m`, a default-mode match refutes the pair and records overload-equal; a strict one
/// refutes nothing and stops at the point. Under the family without `m`, neither mode refutes:
/// both stop at the point, the default one taking no reading. Contrast: outside every scope, as
/// at the load, the match takes no reading and leaves the pair undecided under both families.
#[test]
fn an_overload_family_refutation_follows_the_family_closure() {
    let point = OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS;
    let attempt = |definition: &BackendDefinition, mode: Option<ReadingMode>| {
        let pattern = internal_term(definition, "q{}(X:SortExp{}, Y:SortExp{})");
        let subject = internal_term(definition, "c{}()");
        let scope = mode.map(ReadingScope::enter);
        let result = match_terms_in_definition(MatchMode::Evaluate, definition, &pattern, &subject);
        let recorded = scope
            .as_ref()
            .map(|scope| (scope.readings(), scope.opened()));
        (result, recorded)
    };
    // Over the family whose steps are written at `zero()` only (OVERREC-4C, Q43c).
    let closed = overload_family_text_written(true, false, "");
    let (result, recorded) = attempt(&closed, Some(ReadingMode::Default));
    assert!(
        matches!(
            result,
            MatchResult::Failed(FailReason::DifferentSymbols(..))
        ),
        "{result:?}"
    );
    assert_eq!(recorded, Some((vec![OVERLOAD_EQUAL], None)));
    let (result, recorded) = attempt(&closed, Some(ReadingMode::Strict));
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
    assert_eq!(recorded, Some((Vec::new(), Some(point.into()))));

    let open = overload_family_text_written(false, false, "");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let (result, recorded) = attempt(&open, Some(mode));
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{mode:?}: {result:?}"
        );
        assert_eq!(recorded, Some((Vec::new(), Some(point.into()))), "{mode:?}");
    }
    for definition in [&closed, &open] {
        let (result, recorded) = attempt(definition, None);
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{result:?}"
        );
        assert_eq!(recorded, None);
    }

    // With every step written as kompile writes it the verdicts are the same (k-rust-a8's ruling
    // Q57 of 2026-12-04, re-expected from a refutation reading nothing): the written overload
    // sentences are equations, which state no apartness, so `q(X, Y)` against `c()` is still
    // `overload-equal`'s distinctness, read in the meet-closed family and undecided at the
    // point in the other. Rewrite mode, a rule's pattern against a fixed operand, answers alike
    // (Q52): the default refutation records the reading, a strict match stops at its point.
    let attempt_in = |definition: &BackendDefinition, match_mode: MatchMode, mode: ReadingMode| {
        let pattern = internal_term(definition, "q{}(X:SortExp{}, Y:SortExp{})");
        let subject = internal_term(definition, "c{}()");
        let scope = ReadingScope::enter(mode);
        let result = match_terms_in_definition(match_mode, definition, &pattern, &subject);
        (result, scope.readings(), scope.opened())
    };
    for match_mode in [MatchMode::Evaluate, MatchMode::Rewrite] {
        let written = overload_family_text(true);
        let (result, readings, opened) = attempt_in(&written, match_mode, ReadingMode::Default);
        assert!(
            matches!(result, MatchResult::Failed(_)),
            "{match_mode:?}: {result:?}"
        );
        // Rewrite mode may take the pattern's `q`, an `anywhere` head in both texts, as a rigid
        // normal form, which rests on `functional{}()` (kk:t397's `functional-axiom`). The
        // refutation does not use it: `q` read without it is an overloaded root against the
        // rigid `c()`, refuted all the same, by `overload-equal`'s distinctness at the uncovered
        // arguments alone (kk:t407-overload-uncovered). So the default records overload-equal
        // alone and a strict match stops at overload-uncovered-arguments alone, in both modes
        // (k-rust-a8's ruling (1) of 2026-12-04 on OVERREC-6, re-judging the joint stop Q67
        // gave this pair: an eager classification the answer does not use is over-recording).
        // Where the rigidity enters the refutation (the root read without it is not refuted),
        // the step stays joint (`open_point`'s `stop_jointly` unit tests).
        let (rigid, strict_points): (Vec<ParameterReading>, OpenPoints) =
            (Vec::new(), point.into());
        // A one-point stop: neither alternatives, joint nor conditional.
        assert_eq!(strict_points.kind(), None, "{match_mode:?}");
        let mut expected = rigid.clone();
        expected.push(OVERLOAD_EQUAL);
        assert_eq!((readings, opened), (expected, None), "{match_mode:?}");
        let (result, readings, opened) = attempt_in(&written, match_mode, ReadingMode::Strict);
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{match_mode:?}: {result:?}"
        );
        assert_eq!(
            (readings, opened),
            (Vec::new(), Some(strict_points)),
            "{match_mode:?}"
        );
        let written = overload_family_text(false);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (result, readings, opened) = attempt_in(&written, match_mode, mode);
            assert!(
                matches!(result, MatchResult::Indeterminate { .. }),
                "{match_mode:?} {mode:?}: {result:?}"
            );
            let expected = match mode {
                ReadingMode::Default => (rigid.clone(), Some(point.into())),
                _ => (Vec::new(), Some(strict_points)),
            };
            assert_eq!((readings, opened), expected, "{match_mode:?} {mode:?}");
        }
    }
}

/// The text `fixtures/overload-members-unstated.kore`: a family closed under meets whose
/// productions all carry `constructor{}()`, the general `g(Exp)` over the least `p(Int)` and
/// `s(Key)`, with `Int < Exp` and `Key < Exp` sharing no lower sort, beside the constructors
/// `c()` and `done()` outside it. The text writes the no-confusion of `c` and `done` alone and
/// the one-way sentence of each member: no sentence states a member apart from anything. With
/// `MemberText::Written`, kompile's no-confusion of every two constructors of one sort is written
/// too, members included (`support::with_constructor_axioms`). `MemberText::NoMeet` is the
/// unwritten text `fixtures/overload-members-unstated-no-meet.kore`, with a sort `Low` below
/// both `Int` and `Key` and no production at it: the family is not closed under meets.
/// `MemberText::GeneralUnstated` is the unwritten text
/// `fixtures/overload-members-unstated-general-unstated.kore`, which writes no one-way sentence
/// of the general `g`.
fn member_kind_text(text: MemberText) -> BackendDefinition {
    let syntax = parse_definition(match text {
        MemberText::NoMeet => include_str!("../fixtures/overload-members-unstated-no-meet.kore"),
        MemberText::GeneralUnstated => {
            include_str!("../fixtures/overload-members-unstated-general-unstated.kore")
        }
        _ => include_str!("../fixtures/overload-members-unstated.kore"),
    })
    .expect("the definition parses");
    let syntax = if text == MemberText::Written {
        with_constructor_axioms(syntax)
    } else {
        syntax
    };
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

/// The texts of [`member_kind_text`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MemberText {
    /// No sentence states a member apart from anything; the family is closed under meets.
    Unstated,
    /// Every two constructors' no-confusion written, members included.
    Written,
    /// As `Unstated`, in a family not closed under meets.
    NoMeet,
    /// As `Unstated`, with no one-way sentence of the general member `g`.
    GeneralUnstated,
}

/// How a pair of roots is answered, as [`an_overload_familys_separation_follows_its_text`] pins.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Separation {
    /// Refuted in every scope, nothing recorded, nothing open: a written sentence decides it.
    Written,
    /// kk:t407-overload-uncovered's separation in a family closed under meets: refuted with
    /// `overload-equal` recorded in a default scope, the point open in a strict one.
    OverloadEqual,
    /// kk:t407-overload-uncovered's separation in a family not closed under meets: undecided in
    /// every scope, nothing recorded, the point named.
    OpenAtPoint,
    /// Not refuted in any scope.
    NotRefuted,
}

/// The separation of an overload family's members ([`member_kind_text`]), in both reading modes
/// and both match modes. kk:t407-overload-uncovered governs every member of a family, least
/// members included: kk:t228 scopes the constructor sentence to productions without an overload
/// attribute, so no reading of an attribute states a member apart from anything (k-rust-a8's
/// rulings of 2026-12-04 on OVERREC-8). A written no-confusion sentence is the text's theory,
/// read by its form (`StatedSymbolFacts::apart_from`), and decides its pair by itself
/// (kk:t197-overload-ctor [ruling.kore] (3)).
///
/// Where the text writes no sentence of a member:
/// - a least member against an injection, `p(X)` against `inj{Key, Exp}(key())` (t407 (5)
///   carrying kk:t401-inj-ctor-distinct (3)), and the general member against a constructor
///   outside the family, `g(X)` against `c()`: the separation is t407's (`overload-equal` where
///   the family is closed under meets, Q68);
/// - two least members, `p(X)` against `s(key())`: both are lifted through their written
///   overload axioms to the general `g(inj(X))` and `g(inj(key()))`. The text writes `g`'s
///   one-way sentence (form F3), so the lifts are apart wherever their arguments are, and
///   `inj{Int, Exp}(X)` and `inj{Key, Exp}(key())` are apart by kk:t401-inj-ctor-distinct (2)
///   (settled), `Int` and `Key` sharing no lower sort: refuted through written sentences alone,
///   nothing recorded, in every scope (k-rust-a8's ruling Q-O2 of 2026-12-04, re-pinned from
///   t407's `overload-equal`, which the answer no longer consumes);
/// - the same pair where the text writes no one-way sentence of `g`
///   (`MemberText::GeneralUnstated`): `constructor{}()` states nothing of a production heading
///   an overload axiom's left side, so the written route stops at `g`, and the separation of the
///   two least members is t407's, `overload-equal` in a family closed under meets (k-rust-a8's
///   ruling of 2026-12-04 on OVERREC-9);
/// - the general member against a least one, `g(X)` against `s(key())`: at covered arguments
///   the written overload axiom makes `g(inj(key()))` and `s(key())` one term, so the pair is
///   never refuted (`X` may be `inj{Key, Exp}(key())`);
/// - contrast, two constructors outside every family, `c()` against `done()`: apart by their
///   written no-confusion sentence, nothing recorded.
///
/// Where kompile's no-confusion of every two constructors is written, members included, each
/// pair of applications of two members, or of a member and `c()`, is apart by its sentence:
/// refuted in every scope with nothing recorded, `g(X)` against `s(key())` too (that text has no
/// model: the sentence and the overload axiom contradict at `X = inj(key())`). The injection,
/// which no such sentence names, stays t407's.
///
/// Contrast, the same unwritten text in a family not closed under meets (`MemberText::NoMeet`,
/// `Low < Int` and `Low < Key` with no production at `Low`): `p(i)` and `s(k)` may then be one
/// element at an `i` and a `k` injected from `Low`, arguments no production covers, so each
/// separation that was t407's `overload-equal` is undecided at the point, nothing recorded, in
/// every scope; the pairs no separation decides are answered as before. `p(X)` against
/// `s(key())` among them: `g`'s one way is written there too, but `inj{Int, Exp}(X)` and
/// `inj{Key, Exp}(key())` share the elements injected from `Low` (kk:t401-inj-ctor-distinct
/// (3)), so the written route stops and the pair is undecided at the point.
#[test]
fn an_overload_familys_separation_follows_its_text() {
    use k_rust_backend::definition::FamilyClosure;
    let point = OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS;
    let injection = "inj{SortKey{}, SortExp{}}(key{}())";
    let mut mismatches = Vec::new();
    for text in [
        MemberText::Unstated,
        MemberText::Written,
        MemberText::NoMeet,
        MemberText::GeneralUnstated,
    ] {
        let written = text == MemberText::Written;
        let definition = member_kind_text(text);
        let symbols = definition.symbols();
        assert_eq!(symbols["g"].attributes.head_role(), HeadRole::Uninterpreted);
        assert_eq!(
            symbols["g"].attributes.stated_facts().one_way(),
            text != MemberText::GeneralUnstated,
            "{text:?}"
        );
        assert_eq!(
            symbols["p"].attributes.stated_facts().apart_from("s"),
            written
        );
        assert_eq!(
            symbols["g"].attributes.stated_facts().apart_from("c"),
            written
        );
        let closure = if text == MemberText::NoMeet {
            FamilyClosure::NotMeetClosed
        } else {
            FamilyClosure::MeetClosed
        };
        for member in ["g", "p", "s"] {
            assert_eq!(
                definition.overloads().family(&member.into()),
                Some(closure),
                "{text:?} {member}"
            );
        }
        let separation = if text == MemberText::NoMeet {
            Separation::OpenAtPoint
        } else {
            Separation::OverloadEqual
        };
        let by_text = |unwritten| {
            if written {
                Separation::Written
            } else {
                unwritten
            }
        };
        // Two least members: through `g`'s written one way where the injections' sources share
        // no lower sort, t407's separation elsewhere.
        let least_pair = if text == MemberText::Unstated {
            Separation::Written
        } else {
            by_text(separation)
        };
        for (pattern, subject, expected) in [
            ("p{}(X:SortInt{})", "s{}(key{}())", least_pair),
            ("p{}(X:SortInt{})", injection, separation),
            ("g{}(X:SortExp{})", "c{}()", by_text(separation)),
            (
                "g{}(X:SortExp{})",
                "s{}(key{}())",
                by_text(Separation::NotRefuted),
            ),
            ("c{}()", "done{}()", Separation::Written),
        ] {
            let pattern_term = internal_term(&definition, pattern);
            let subject_term = internal_term(&definition, subject);
            for match_mode in [MatchMode::Evaluate, MatchMode::Rewrite] {
                for mode in [ReadingMode::Default, ReadingMode::Strict] {
                    let scope = ReadingScope::enter(mode);
                    let result = match_terms_in_definition(
                        match_mode,
                        &definition,
                        &pattern_term,
                        &subject_term,
                    );
                    let recorded = (scope.readings(), scope.opened());
                    drop(scope);
                    let failed = matches!(result, MatchResult::Failed(_));
                    let indeterminate = matches!(result, MatchResult::Indeterminate { .. });
                    let holds = match (expected, mode) {
                        (Separation::NotRefuted, _) => !failed,
                        (Separation::OpenAtPoint, _) => {
                            indeterminate && recorded == (Vec::new(), Some(point.into()))
                        }
                        (Separation::OverloadEqual, ReadingMode::Strict) => {
                            indeterminate && recorded == (Vec::new(), Some(point.into()))
                        }
                        (Separation::OverloadEqual, _) => {
                            failed && recorded == (vec![OVERLOAD_EQUAL], None)
                        }
                        (Separation::Written, _) => failed && recorded == (Vec::new(), None),
                    };
                    if !holds {
                        let outcome = if failed {
                            "Failed"
                        } else if indeterminate {
                            "Indeterminate"
                        } else {
                            "Success"
                        };
                        mismatches.push(format!(
                            "{text:?} {match_mode:?} {mode:?} {pattern} {subject}: \
                             expected {expected:?}, got {outcome} {recorded:?}"
                        ));
                    }
                }
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// How [`the_written_lift_route_decides_by_its_most_apart_argument_pair`] expects a pair to be
/// answered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LiftRoute {
    /// Refuted in every scope, with nothing recorded and nothing open.
    Apart,
    /// The route decides nothing. The family is not closed under meets, so
    /// kk:t407-overload-uncovered's separation is undecided at its point in every scope, with
    /// nothing recorded.
    OpenAtOverloadPoint,
}

/// The written route through two overload lifts, argument by argument (k-rust-a8's ruling Q-O3
/// of 2026-12-04). The text is `fixtures/overload-lift-arguments.kore`: a general `g(Exp, Exp,
/// Tag)` over the least `p(Int, Exp, Tag)` and `s(Key, Exp, Tag)`, with written overload axioms
/// and written one-way sentences (form F3) of all three. `Low` is below both `Int` and `Key`
/// and has no production, so the family is not closed under meets. `c` and `done` are written
/// apart (F2). `e`, `a` and `b` are free constructors that no sentence names. `cat` carries
/// `constructor{}()` and `unit{}(nil())`, so kk:t100-ctor-unit's convention adds its unit law,
/// an equation of the theory that `cat` heads though no sentence of the text writes it. `bag`
/// carries `assoc{}()` and `comm{}()` and no `constructor{}()`, as kompile writes such a
/// production (kk:t406-ctor-algebraic-attribute).
///
/// `p(X, …)` against `s(key(), …)` lifts to `g(inj{Int, Exp}(X), …)` against
/// `g(inj{Key, Exp}(key()), …)`. The first argument pair can meet at elements injected from
/// `Low` (kk:t401-inj-ctor-distinct (3)), so each case is decided by the other two pairs:
///
/// - `c()` and `c()`: no pair is apart. This is the cause contrast: the route decides nothing,
///   and t407's separation of two least members in a family not closed under meets is undecided
///   at its point.
/// - `c()` and `done()`: apart by their written F2. Refuted, nothing recorded, in every scope
///   (Q-O3 (a)).
/// - `e()` and `c()`: two free constructors of one sort, both carrying `constructor{}()`,
///   neither in an overload family, neither heading an equation of the theory. Every reading of
///   kk:t396 holds them apart (`ConstructorGround::ReadingFree`;
///   krs/semantics/kore/texts/t396-ctor-attribute-alone/entry.toml (4), "Where no sentence
///   stands against it, it holds"). Refuted, nothing recorded.
/// - `c()` and `inj{Int, Exp}(one())`: a constructor production without overloads against an
///   injection into its sort, apart by the settled t401 (1). Refuted, nothing recorded (Q-O3
///   (c)).
/// - `a()` and `b()`: the same as `e()` and `c()` at the third argument. Refuted, nothing
///   recorded. A pair that only `constructors-unless-equated` holds apart
///   (`ConstructorGround::AttributeOnly`) needs a sentence `X = b()`, which no text the backend
///   loads writes (ruling a8 2026-12-02). Its pin is the lib test
///   `tests::matching::the_written_lift_route_holds_a_constructor_reading_pair_back`, which
///   marks `a` and `b` on this text's symbol table.
/// - `done()` and `c()` beside `b()` and `a()`: the most apart pair decides, so the written F2
///   refutes with nothing recorded.
/// - `c()` and `cat(c(), c())`: `cat` heads its unit law, an equation the convention adds, so
///   `constructors-unless-equated` states no no confusion of it (t396 (11)), and the pair is not
///   reading-free. The route decides nothing, and t407 is undecided at its point, as for `c()`
///   and `c()`.
/// - `c()` and `bag(c(), c())`: `bag` does not carry `constructor{}()`, so no reading of t396
///   speaks of the pair (t396 (6)). The route decides nothing, as for `cat`.
///
/// In `fixtures/overload-lift-arguments-meet-closed.kore` there is no `Low`, so the family is
/// closed under meets and its two least members share no covered argument. That is the one place
/// where t407 would separate them without t396. There `inj{Int, Exp}(X)` and
/// `inj{Key, Exp}(key())` are apart by t401 (2) (settled), so the route is refuted with nothing
/// recorded whatever the other pairs rest on. Where t407 stands without t396, the route already
/// stands without any reading, so the two never arise as alternatives
/// (`Matcher::written_lifts_apart`).
#[test]
fn the_written_lift_route_decides_by_its_most_apart_argument_pair() {
    use k_rust_backend::definition::FamilyClosure;
    let load = |text: &str| {
        let syntax = parse_definition(text).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
    };
    let not_closed = load(include_str!("../fixtures/overload-lift-arguments.kore"));
    let closed = load(include_str!(
        "../fixtures/overload-lift-arguments-meet-closed.kore"
    ));
    for (definition, closure) in [
        (&not_closed, FamilyClosure::NotMeetClosed),
        (&closed, FamilyClosure::MeetClosed),
    ] {
        let symbols = definition.symbols();
        assert_eq!(symbols["g"].attributes.head_role(), HeadRole::Uninterpreted);
        assert!(symbols["g"].attributes.stated_facts().one_way());
        assert!(symbols["c"].attributes.stated_facts().apart_from("done"));
        assert!(!symbols["c"].attributes.stated_facts().apart_from("e"));
        assert!(!symbols["a"].attributes.stated_facts().apart_from("b"));
        for member in ["g", "p", "s"] {
            assert_eq!(
                definition.overloads().family(&member.into()),
                Some(closure),
                "{closure:?} {member}"
            );
        }
    }
    let pattern = "p{}(X:SortInt{}, c{}(), a{}())";
    let cases = [
        (
            &not_closed,
            pattern,
            "s{}(key{}(), c{}(), a{}())",
            LiftRoute::OpenAtOverloadPoint,
        ),
        (
            &not_closed,
            pattern,
            "s{}(key{}(), done{}(), a{}())",
            LiftRoute::Apart,
        ),
        (
            &not_closed,
            "p{}(X:SortInt{}, e{}(), a{}())",
            "s{}(key{}(), c{}(), a{}())",
            LiftRoute::Apart,
        ),
        (
            &not_closed,
            pattern,
            "s{}(key{}(), inj{SortInt{}, SortExp{}}(one{}()), a{}())",
            LiftRoute::Apart,
        ),
        (
            &not_closed,
            pattern,
            "s{}(key{}(), c{}(), b{}())",
            LiftRoute::Apart,
        ),
        (
            &not_closed,
            pattern,
            "s{}(key{}(), cat{}(c{}(), c{}()), a{}())",
            LiftRoute::OpenAtOverloadPoint,
        ),
        (
            &not_closed,
            pattern,
            "s{}(key{}(), bag{}(c{}(), c{}()), a{}())",
            LiftRoute::OpenAtOverloadPoint,
        ),
        (
            &not_closed,
            pattern,
            "s{}(key{}(), done{}(), b{}())",
            LiftRoute::Apart,
        ),
        (
            &closed,
            pattern,
            "s{}(key{}(), c{}(), b{}())",
            LiftRoute::Apart,
        ),
    ];
    let overload_point = OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS;
    let mut mismatches = Vec::new();
    for (definition, pattern, subject, expected) in cases {
        let pattern_term = internal_term(definition, pattern);
        let subject_term = internal_term(definition, subject);
        for match_mode in [MatchMode::Evaluate, MatchMode::Rewrite] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(mode);
                let result =
                    match_terms_in_definition(match_mode, definition, &pattern_term, &subject_term);
                let recorded = (scope.readings(), scope.opened());
                drop(scope);
                let failed = matches!(result, MatchResult::Failed(_));
                let open = matches!(
                    result,
                    MatchResult::Indeterminate { .. } | MatchResult::Undecided(_)
                );
                let holds = match (expected, mode) {
                    (LiftRoute::Apart, _) => failed && recorded == (Vec::new(), None),
                    (LiftRoute::OpenAtOverloadPoint, _) => {
                        open && recorded == (Vec::new(), Some(overload_point.into()))
                    }
                };
                if !holds {
                    mismatches.push(format!(
                        "{match_mode:?} {mode:?} {pattern} {subject}: expected {expected:?}, \
                         got {result:?} {recorded:?}"
                    ));
                }
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// A rule's pattern `q(X, Y)` against the least production's term `l(one(), c())`, lifted
/// through the written step of `q` over `l` to `q(inj(one()), c())`, whose root the lift fixes.
/// Rewrite mode may take the pattern's `q` (an `anywhere` head) as a rigid normal form, which
/// rests on `functional{}()` alone (kk:t397's `functional-axiom`). The decomposition does not
/// use it: `q` read up to equations against an application of its own symbol is decomposed all
/// the same, so the match asks nothing of the classification. A default run records nothing
/// (it recorded `functional-axiom`) and a strict run matches without stopping (it stopped at
/// functional-attribute-meaning): k-rust-a8's ruling (1) of 2026-12-04 on OVERREC-7, a record
/// holds exactly the readings the answer rests on. Contrast:
/// [`an_overload_family_refutation_follows_the_family_closure`], where the answer rests on the
/// separation and records `overload-equal`; the joint step, where the refutation rests on the
/// rigidity, is pinned by `open_point`'s `stop_jointly` unit tests.
#[test]
fn a_decomposition_that_holds_up_to_equations_records_no_root_classification() {
    let definition = overload_family_text(false);
    let pattern = internal_term(&definition, "q{}(X:SortExp{}, Y:SortExp{})");
    let subject = internal_term(&definition, "l{}(one{}(), c{}())");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let scope = ReadingScope::enter(mode);
        let result = match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject);
        assert!(
            matches!(result, MatchResult::Success(_)),
            "{mode:?}: {result:?}"
        );
        assert_eq!(
            (scope.readings(), scope.opened()),
            (Vec::new(), None),
            "{mode:?}"
        );
    }
}

/// The reading `injective-attribute-meaning#injectivity-unless-equated`, kk:t493's default.
const INJECTIVITY_UNLESS_EQUATED: ParameterReading = ParameterReading {
    parameter: "injective-attribute-meaning",
    reading: "injectivity-unless-equated",
};

/// The rule `hold(k(l(X, E))) => done()` of [`under_a_non_free_head_the_match_takes_no_reading_and_the_closed_family_simplifier_does`],
/// with `k` declared with `k_attributes`.
fn held_rule(k_attributes: &str) -> String {
    format!(
        r#"
  symbol hold{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol k{{}}(SortExp{{}}) : SortExp{{}} [{k_attributes}]
  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(hold{{}}(k{{}}(l{{}}(X:SortInt{{}}, E:SortExp{{}}))), \top{{SortExp{{}}}}()),
      \and{{SortExp{{}}}}(done{{}}(), \top{{SortExp{{}}}}())
  ) [label{{}}("held")]
"#
    )
}

/// The separation is consulted only where an answer rests on it. Under `k`, a symbol declared
/// `functional{}()` alone, which is not free and states nothing of two of its applications at
/// different arguments, the rule `hold(k(l(X, E))) => done()` matches `hold(k(r(c(), one())))`
/// at most by one instance: equal applications of `k` need not have equal arguments, so a clash
/// of `l(X, E)` against `r(c(), one())` under that instance refutes nothing, and the attempt's
/// answer is the same whether `l` and `r` are separated there or not. So in both families and
/// both modes the rule's match takes no reading and names no point, and in the family without
/// `m`, where `l` and `r` are constructors no equation rewrites, no leaf of the run records
/// overload-equal or names the point either. In the closed family the run does take the reading,
/// elsewhere: simplifying the subject's `r(c(), one())` tries `r`'s overload equation over `m`,
/// `r(inj(X), Y) = m(X, Y)`, which does not apply there only by `r`'s distinctness at the
/// uncovered arguments `(c(), one())` (site (i)). A default run records overload-equal for that,
/// beside overload-covered-arguments#overload-equal, which its load records; a strict one stops
/// there, at the subject.
/// Contrast: in the same text the rule `go(l(X, E)) => done()` at `go(r(c(), one()))`, where
/// the clash refutes the rule, still takes the reading in the closed family
/// ([`a_lift_refuted_at_uncovered_arguments_follows_the_family_closure`]); and with `k` declared
/// `injective{}()` too, which no equation heads, the clash under `k` bears on the run's answer
/// ([`under_an_injective_head_no_equation_heads_the_clash_bears_on_the_run`]).
#[test]
fn under_a_non_free_head_the_match_takes_no_reading_and_the_closed_family_simplifier_does() {
    let wrapped = held_rule("functional{}()");
    let wrapped = wrapped.as_str();
    const HELD: &str = "hold{}(k{}(r{}(c{}(), one{}())))";
    for meet in [true, false] {
        let definition = overload_family_text_written(meet, false, wrapped);
        let pattern = internal_term(&definition, "hold{}(k{}(l{}(X:SortInt{}, E:SortExp{})))");
        let subject = internal_term(&definition, HELD);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let result =
                match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject);
            assert!(
                !matches!(result, MatchResult::Failed(_)),
                "{meet} {mode:?}: {result:?}"
            );
            assert_eq!(
                (scope.readings(), scope.opened()),
                (Vec::new(), None),
                "{meet} {mode:?}: {result:?}"
            );
        }
    }
    let open = overload_family_text_written(false, false, wrapped);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let leaves = run(&open, HELD, mode);
        assert!(!leaves.is_empty(), "{mode:?}");
        assert!(
            leaves.iter().all(|leaf| !leaf.readings().contains(&OVERLOAD_EQUAL)
                && !matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason) if names_overload_row(reason))),
            "{mode:?}: {leaves:#?}"
        );
    }
    let closed = overload_family_text_written(true, false, wrapped);
    let held = internal_term(&closed, HELD);
    let leaves = run(&closed, HELD, ReadingMode::Default);
    // The closed family's anywhere heads and `k` have their one value from `functional{}()`
    // alone, so the run's steps also take kk:t397's `functional-axiom`.
    assert!(
        !leaves.is_empty()
            && leaves.iter().all(|leaf| leaf.readings()
                == [FUNCTIONAL_AXIOM, COVERED_OVERLOAD_EQUAL, OVERLOAD_EQUAL]),
        "{leaves:#?}"
    );
    // A strict run stops at the start's simplification of `r(c(), one())`, site (i), before any
    // rule is tried (re-expected from the step's Indeterminate stop: the start's stop is polled).
    let strict = run(&closed, HELD, ReadingMode::Strict);
    assert!(
        stopped_at_start(&strict, &held, "overload-uncovered-arguments"),
        "{strict:#?}"
    );
    let closed = overload_family_text_written(true, false, wrapped);
    let subject = internal_term(&closed, "go{}(r{}(c{}(), one{}()))");
    let refuted = run(&closed, "go{}(r{}(c{}(), one{}()))", ReadingMode::Default);
    // As in `a_lift_refuted_at_uncovered_arguments_follows_the_family_closure`: the refutation
    // rests on `functional-axiom` too, and the load's reading is listed.
    assert!(
        matches!(
            refuted.as_slice(),
            [leaf] if leaf.pattern.term == subject
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == [FUNCTIONAL_AXIOM, COVERED_OVERLOAD_EQUAL, OVERLOAD_EQUAL]
        ),
        "{refuted:#?}"
    );
}

/// Contrast to [`under_a_non_free_head_the_match_takes_no_reading_and_the_closed_family_simplifier_does`]:
/// `k` declared `functional{}()` and `injective{}()`, and no equation of the text has an
/// application of `k` as its left side. kk:t493's default `injectivity-unless-equated` then
/// states `k`'s no confusion with itself, and `k(r(c(), one()))` denotes one element (by
/// `functional{}()` alone, kk:t397's `functional-axiom`), so `k(l(X, E)) = k(r(c(), one()))` is
/// `l(X, E) = r(c(), one())`: the clash under `k` now bears on the rule's answer, and it is
/// the overload row's question. The match itself still decides nothing and takes no reading
/// (matching reads no injectivity from the attribute); the run's unification decomposes the pair
/// under the reading. In the family without `m`, `l` and `r` meet at the uncovered arguments
/// `(c(), one())` and nothing decides them, so a default run ends
/// open(overload-uncovered-arguments) at the subject, recording the readings the decomposition
/// took. In the closed family a default run records the injectivity beside overload-equal and
/// does not step. A strict run takes none and stops at its start, before any rule is tried, where
/// the start's simplification meets a point and that stop is polled: in the family without `m`
/// open(functional-attribute-meaning) (`k` is `functional{}()` alone), in the closed family
/// open(overload-uncovered-arguments), `r`'s overload equation over `m` being left at
/// `r(c(), one())` only by `r`'s distinctness at the uncovered arguments (site (i)). (Re-expected
/// from the step's open(overload-uncovered-arguments) in both families, which the start's
/// unpolled stop let the run reach.)
#[test]
fn under_an_injective_head_no_equation_heads_the_clash_bears_on_the_run() {
    let wrapped = held_rule("functional{}(), injective{}()");
    let wrapped = wrapped.as_str();
    const HELD: &str = "hold{}(k{}(r{}(c{}(), one{}())))";
    for meet in [true, false] {
        let definition = overload_family_text_written(meet, false, wrapped);
        let pattern = internal_term(&definition, "hold{}(k{}(l{}(X:SortInt{}, E:SortExp{})))");
        let subject = internal_term(&definition, HELD);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let result =
                match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject);
            assert!(
                !matches!(result, MatchResult::Failed(_)),
                "{meet} {mode:?}: {result:?}"
            );
            assert_eq!(
                (scope.readings(), scope.opened()),
                (Vec::new(), None),
                "{meet} {mode:?}: {result:?}"
            );
        }
    }
    let open = overload_family_text_written(false, false, wrapped);
    let held = internal_term(&open, HELD);
    let leaves = run(&open, HELD, ReadingMode::Default);
    assert!(
        open_at_overload_row_reading(
            &leaves,
            &held,
            &[
                FUNCTIONAL_AXIOM,
                INJECTIVITY_UNLESS_EQUATED,
                COVERED_OVERLOAD_EQUAL
            ]
        ),
        "Default: {leaves:#?}"
    );
    // A strict run stops at its start, before the step: the start's simplification of the
    // subject meets kk:t397's point (`k` is `functional{}()` alone), and that stop is now polled
    // (re-expected from the step's open(overload-uncovered-arguments), which
    // the start's unpolled stop let the run reach).
    let strict = run(&open, HELD, ReadingMode::Strict);
    assert!(
        stopped_at_start(&strict, &held, "functional-attribute-meaning"),
        "Strict: {strict:#?}"
    );

    let closed = overload_family_text_written(true, false, wrapped);
    let held = internal_term(&closed, HELD);
    // The decomposed `l(X, E) = r(c(), one())` is kept as a constraint: `l` and `r` are
    // equation heads in the closed family, and `l(X, E)` is no normal form on every instance.
    // The matcher's family refutation (`go(..)`, above) is not reached from the unifier, so the
    // default run does not step and leaves the constraint to a solver, which this run has none
    // of: undecided at the subject, recording the injectivity beside overload-equal.
    let leaves = run(&closed, HELD, ReadingMode::Default);
    assert!(
        matches!(
            leaves.as_slice(),
            [leaf] if leaf.pattern.term == held
                && matches!(leaf.halt_reason, HaltReason::Indeterminate(_))
                && leaf.readings() == [
                    FUNCTIONAL_AXIOM,
                    INJECTIVITY_UNLESS_EQUATED,
                    COVERED_OVERLOAD_EQUAL,
                    OVERLOAD_EQUAL
                ]
        ),
        "Default: {leaves:#?}"
    );
    // A strict run stops at its start: simplifying `r(c(), one())` meets site (i), as in
    // [`under_a_non_free_head_the_match_takes_no_reading_and_the_closed_family_simplifier_does`]
    // (re-expected from the step's stop, which the start's unpolled stop let the run reach).
    let strict = run(&closed, HELD, ReadingMode::Strict);
    assert!(
        stopped_at_start(&strict, &held, "overload-uncovered-arguments"),
        "Strict: {strict:#?}"
    );
}

/// The matcher's decomposition of two applications of one production of the family, site (i):
/// that `l(X, c())` is not `l(one(), done())` is `l`'s injectivity at uncovered arguments
/// (kk:t407-overload-uncovered). In the family without `m` the policy picks
/// overload-equal-covered-only, which does not give it, so the free pair `p(l(X, c()), c())`
/// against `p(l(one(), done()), c())` is left undecided and names the point in both modes.
/// Against `p(l(one(), done()), done())`, though, the clash of `c()` and `done()` refutes the
/// pair in every reading: the match fails in both modes, taking no reading and naming no point.
#[test]
fn an_overloaded_decomposition_asks_the_family_only_where_the_refutation_rests_on_it() {
    const P: &str = "  symbol p{}(SortExp{}, SortExp{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]\n";
    const PATTERN: &str = "p{}(l{}(X:SortInt{}, c{}()), c{}())";
    const RESTS: &str = "p{}(l{}(one{}(), done{}()), c{}())";
    const ELSEWHERE: &str = "p{}(l{}(one{}(), done{}()), done{}())";
    // Re-built (OVERREC-4C, k-rust-a8's ruling Q48 (a) of 2026-12-04): a decomposition crosses
    // only the steps its production is the greater of, so the pin needs `l` the greater of a
    // step the text does not write: the family closed by `m`, with the step `(l, m)` written at
    // `zero()` only. `l` is rigid by `functional{}()` alone there, so every attempt reads its
    // root by `functional-axiom` (a strict scope stops first at that point). Where the
    // refutation rests on `l`'s injectivity (`c()` against `done()` below it), the default scope
    // takes overload-equal; where `c()` against `done()` at `p`'s second argument refutes the
    // pair anyway, it takes none.
    let unwritten = overload_family_text_written(true, false, P);
    let rigid = || Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into());
    let observed =
        |subject: &str, mode: ReadingMode| observe_match(&unwritten, mode, PATTERN, subject);
    assert_eq!(
        observed(RESTS, ReadingMode::Default),
        ("failed", vec![FUNCTIONAL_AXIOM, OVERLOAD_EQUAL], None)
    );
    assert_eq!(
        observed(RESTS, ReadingMode::Strict),
        ("indeterminate", Vec::new(), rigid())
    );
    assert_eq!(
        observed(ELSEWHERE, ReadingMode::Default),
        ("failed", vec![FUNCTIONAL_AXIOM], None)
    );
    // Contrast: in the family without `m`, `l` is the greater of no step, so its decomposition
    // crosses none (Q48 (a)) and is a free constructor's: both subjects are refuted in both
    // modes, reading nothing and naming no point, whether or not the family's other steps are
    // written.
    for written in [true, false] {
        let open = overload_family_text_written(false, written, P);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            for subject in [RESTS, ELSEWHERE] {
                assert_eq!(
                    observe_match(&open, mode, PATTERN, subject),
                    ("failed", Vec::new(), None),
                    "{written} {mode:?} {subject}"
                );
            }
        }
    }
}

/// The run at an uncovered tuple of KCore's family without `m`, the family that is not closed
/// under meets: `go(l(X, E)) => done()` at `go(r(c(), one()))`. `l(X, E)` is `r(c(), one())`
/// only where `l` and `r` meet at arguments no production more specific than both covers, and
/// overload-equal-covered-only states nothing there, so no reading refutes the rule or applies
/// it: the run ends open(overload-uncovered-arguments) at the subject in both modes, taking no
/// reading. Contrast: with `m` the family is closed, and the default run refutes the rule and
/// records overload-equal ([`a_lift_refuted_at_uncovered_arguments_follows_the_family_closure`]).
///
/// The unifier keeps the clash as the constraint `l(X, E) = r(c(), one())`, and the apartness
/// search that simplifies it (`Term::apart_with`) asks the same gate at the two roots, so the
/// constraint stays undecided and names the point.
#[test]
fn a_run_at_uncovered_arguments_of_an_open_family_is_open() {
    const UNCOVERED: &str = "go{}(r{}(c{}(), one{}()))";
    // The steps written at `zero()` only (OVERREC-4C, Q43c); the written family is the contrast
    // at the end.
    let open = overload_family_text_written(false, false, "");
    let subject = internal_term(&open, UNCOVERED);
    // The text writes no no-confusion sentence of the members `l` and `r`
    // (`load_members_unstated`): their clash is kk:t407's separation alone, open whatever
    // `functional{}()` means, so the open leaf records only the load's
    // overload-covered-arguments#overload-equal (k-rust-a8's ruling (1) of 2026-12-04 on
    // OVERREC-7; re-recorded on OVERREC-9 from `functional-axiom` taken too, which read the
    // roots as values' roots for the members' written sentence).
    let leaves = run(&open, UNCOVERED, ReadingMode::Default);
    assert!(
        open_at_overload_row_reading(&leaves, &subject, &[COVERED_OVERLOAD_EQUAL]),
        "Default: {leaves:#?}"
    );
    let leaves = run(&open, UNCOVERED, ReadingMode::Strict);
    assert!(
        open_at_overload_row(&leaves, &subject),
        "Strict: {leaves:#?}"
    );

    // With the steps `(q, l)` and `(q, r)` written as kompile writes them, `l(X, E)` is
    // `q(inj(X), E)` and `r(c(), one())` is `q(c(), inj(one()))` by sentences of the text, and
    // `inj(X)` is apart from `c()` (kk:t401-inj-ctor-distinct); but comparing the two lifts
    // decomposes `q`, which no written sentence states one way (the written steps are
    // equations, which state no injectivity), so the refutation rests on kk:t407's injectivity
    // at uncovered arguments, which this family's policy does not give: the run is open at the
    // subject in both modes as above (re-recorded, k-rust-a8's ruling OVLCLEAN-3 of 2026-12-04;
    // before, both runs were stuck at the subject reading no overload row).
    let written = overload_family_text(false);
    let subject = internal_term(&written, UNCOVERED);
    let leaves = run(&written, UNCOVERED, ReadingMode::Default);
    assert!(
        open_at_overload_row_reading(&leaves, &subject, &[COVERED_OVERLOAD_EQUAL]),
        "written, Default: {leaves:#?}"
    );
    let leaves = run(&written, UNCOVERED, ReadingMode::Strict);
    assert!(
        open_at_overload_row(&leaves, &subject),
        "written, Strict: {leaves:#?}"
    );
}

/// The library's `Set` (of `KItem`s), holding the overload family's terms under `Exp < KItem`
/// and `tag()` of the unrelated sort `Tag`, and two rules that pick an element `element`, an
/// application of a production of the family over `X:Int` and `E`, out of a bag of them:
/// `pick`, whose right side reads `X`, and `drop` under `bin`, whose right side reads neither
/// `X` nor `E`.
fn overloaded_set(element: &str) -> String {
    OVERLOADED_SET.replace("ELEMENT", element)
}

/// [`overloaded_set`]'s sentences, `ELEMENT` standing for the picked element.
const OVERLOADED_SET: &str = r#"
  sort SortKItem{} []
  sort SortTag{} []
  symbol tag{}() : SortTag{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(Val:SortKItem{},
      \equals{SortKItem{}, R}(Val:SortKItem{}, inj{SortExp{}, SortKItem{}}(From:SortExp{})))
      [subsort{SortExp{}, SortKItem{}}()]
  axiom{R} \exists{R}(Val:SortKItem{},
      \equals{SortKItem{}, R}(Val:SortKItem{}, inj{SortTag{}, SortKItem{}}(From:SortTag{})))
      [subsort{SortTag{}, SortKItem{}}()]
  hooked-sort SortSet{}
    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
  hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol setItem{}(SortKItem{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  symbol bag{}(SortSet{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  symbol bin{}(SortSet{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  symbol got{}(SortInt{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortExp{}}(
      \and{SortExp{}}(bag{}(setConcat{}(
          setItem{}(inj{SortExp{}, SortKItem{}}(ELEMENT)), Rest:SortSet{})),
        \top{SortExp{}}()),
      \and{SortExp{}}(got{}(X:SortInt{}), \top{SortExp{}}())
  ) [label{}("pick")]
  axiom{} \rewrites{SortExp{}}(
      \and{SortExp{}}(bin{}(setConcat{}(
          setItem{}(inj{SortExp{}, SortKItem{}}(ELEMENT)), Rest:SortSet{})),
        \top{SortExp{}}()),
      \and{SortExp{}}(done{}(), \top{SortExp{}}())
  ) [label{}("drop")]
"#;

/// overload-uncovered-arguments in a rewrite-mode collection match: the rule `pick`,
/// `bag(SetItem(p(X, E)) Rest) => got(X)`, at `bag(SetItem(p(one(), a)) SetItem(tag()))`, `p` a
/// constructor production of the family no equation is headed by, so that nothing but the
/// rule's match asks the row: `m(X:Int, E:Int)` at `a = one()` in the family closed by `m`, and
/// `l(X:Int, E:Exp)` at `a = c()` in the family without it. The collection solver places
/// `p(X, E)` at `p(one(), a)` and decomposes the two applications of `p`: `X = one()`, `E = a`
/// make them equal, so the rule applies by those bindings in every reading, but they are the
/// only ones (so `got(one())` the only successor) only by `p`'s injectivity at `(one(), a)`,
/// which no more specific production covers: overload-equal's. In the closed family the policy
/// picks overload-equal: a default run steps to `got(one())` and records it; a strict run stops
/// at the subject, open(overload-uncovered-arguments), taking none. In the other the policy
/// picks overload-equal-covered-only, which does not give it: both runs stop there, taking no
/// reading of the row. (Before, the solution's bindings were read as forced: the run stepped
/// with no reading.) Contrast: `drop`, `bin(..) => done()`, reads neither `X` nor `E`, so every
/// assignment of `p`'s arguments gives its successor, and its step asks nothing: both runs in
/// both families step to `done()` with no reading of the row.
#[test]
fn a_collection_match_through_an_overloaded_production_asks_the_row() {
    let bag = |root: &str, element: &str| {
        format!(
            "{root}{{}}(setConcat{{}}(setItem{{}}(inj{{SortExp{{}}, SortKItem{{}}}}({element})), \
             setItem{{}}(inj{{SortTag{{}}, SortKItem{{}}}}(tag{{}}()))))"
        )
    };
    let families = [
        (
            "closed",
            overload_family_text_with(true, &overloaded_set("m{}(X:SortInt{}, E:SortInt{})")),
            "m{}(one{}(), one{}())",
        ),
        (
            "open",
            overload_family_text_with(false, &overloaded_set("l{}(X:SortInt{}, E:SortExp{})")),
            "l{}(one{}(), c{}())",
        ),
    ];
    for (family, definition, element) in &families {
        let pick = bag("bag", element);
        let got = internal_term(definition, "got{}(one{}())");
        // Re-recorded (OVERREC-4C, k-rust-a8's ruling Q48 (a) of 2026-12-04), as at the direct
        // match: decomposing `m` or `l`, the greater of no step, crosses none, so the solution's
        // bindings are forced and both runs step to `got(one())` reading no row.
        let leaves = run(definition, &pick, ReadingMode::Default);
        assert!(
            past_the_step_reading_no_overload_row(&leaves, &got, ReadingMode::Default)
                && leaves[0].readings() == [ONE_VALUE, FUNCTIONAL_AXIOM, COVERED_OVERLOAD_EQUAL],
            "{family}, Default: {leaves:#?}"
        );
        let leaves = run(definition, &pick, ReadingMode::Strict);
        assert!(
            past_the_step_reading_no_overload_row(&leaves, &got, ReadingMode::Strict),
            "{family}, Strict: {leaves:#?}"
        );

        let drop = bag("bin", element);
        let done = internal_term(definition, "done{}()");
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let leaves = run(definition, &drop, mode);
            assert!(
                past_the_step_reading_no_overload_row(&leaves, &done, mode),
                "{family}, drop, {mode:?}: {leaves:#?}"
            );
        }
    }
}

/// [`a_collection_match_through_an_overloaded_production_asks_the_row`]'s rules outside a
/// collection, `ELEMENT` standing for the decomposed pattern: `head`, `hd(ELEMENT) => got(X)`,
/// whose right side reads `X`, and `tail`, `tl(ELEMENT) => done()`, which reads neither `X` nor
/// `E`.
const OVERLOADED_DIRECT: &str = r#"
  symbol hd{}(SortExp{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  symbol tl{}(SortExp{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  symbol got{}(SortInt{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortExp{}}(
      \and{SortExp{}}(hd{}(ELEMENT), \top{SortExp{}}()),
      \and{SortExp{}}(got{}(X:SortInt{}), \top{SortExp{}}())
  ) [label{}("head")]
  axiom{} \rewrites{SortExp{}}(
      \and{SortExp{}}(tl{}(ELEMENT), \top{SortExp{}}()),
      \and{SortExp{}}(done{}(), \top{SortExp{}}())
  ) [label{}("tail")]
"#;

/// overload-uncovered-arguments at a rule's direct match (`rewrite::apply`'s `initial_match`),
/// as [`a_collection_match_through_an_overloaded_production_asks_the_row`] at a collection's:
/// the rule `head`, `hd(p(X, E)) => got(X)`, at `hd(p(one(), a))`, with `p(X, E)` the same
/// pattern at the same subject in each family. The match decomposes the two applications of
/// `p`: `X = one()`, `E = a` make them equal, so the rule applies by them in every reading, but
/// `got(one())` is the only successor only by `p`'s injectivity at `(one(), a)`, which no more
/// specific production covers. In the family closed by `m` a default run steps to `got(one())`
/// and records overload-equal; a strict run stops at the subject, taking none. In the family
/// without `m` both runs stop there, taking no reading of the row. (Before, the match's bindings
/// were read as forced: both runs stepped to `got(one())` with no reading, strict included.)
/// Contrast: `tail`, `tl(p(X, E)) => done()`, reads neither variable, so its step asks nothing:
/// both runs in both families step to `done()` with no reading of the row.
#[test]
fn a_direct_match_through_an_overloaded_production_asks_the_row() {
    let families = [
        (
            "closed",
            overload_family_text_with(
                true,
                &OVERLOADED_DIRECT.replace("ELEMENT", "m{}(X:SortInt{}, E:SortInt{})"),
            ),
            "m{}(one{}(), one{}())",
        ),
        (
            "open",
            overload_family_text_with(
                false,
                &OVERLOADED_DIRECT.replace("ELEMENT", "l{}(X:SortInt{}, E:SortExp{})"),
            ),
            "l{}(one{}(), c{}())",
        ),
    ];
    for (family, definition, element) in &families {
        let head = format!("hd{{}}({element})");
        let got = internal_term(definition, "got{}(one{}())");
        // Re-recorded (OVERREC-4C, k-rust-a8's ruling Q48 (a) of 2026-12-04): `m` and `l` are
        // the greater of no step, so decomposing them crosses none and the bindings are forced,
        // as a free constructor's: both runs step to `got(one())` with no reading of the row
        // (the end asks the count's pair, ruling a8). A rule's match through the greater of an
        // unwritten step is not pinned: the family with `(l, m)` written at `zero()` only reads
        // overload-equal already in the subject's simplification (site (i)), before any rule.
        let leaves = run(definition, &head, ReadingMode::Default);
        assert!(
            past_the_step_reading_no_overload_row(&leaves, &got, ReadingMode::Default)
                && leaves[0].readings() == [ONE_VALUE, FUNCTIONAL_AXIOM, COVERED_OVERLOAD_EQUAL],
            "{family}, Default: {leaves:#?}"
        );
        let leaves = run(definition, &head, ReadingMode::Strict);
        assert!(
            past_the_step_reading_no_overload_row(&leaves, &got, ReadingMode::Strict),
            "{family}, Strict: {leaves:#?}"
        );

        let tail = format!("tl{{}}({element})");
        let done = internal_term(definition, "done{}()");
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let leaves = run(definition, &tail, mode);
            assert!(
                past_the_step_reading_no_overload_row(&leaves, &done, mode),
                "{family}, tail, {mode:?}: {leaves:#?}"
            );
        }
    }
}

/// Whether `leaves` is one leaf at `done`, past a step that read no row of
/// overload-uncovered-arguments: a default run records no `overload-equal` of it and is stuck
/// there; a strict run reaches `done` too and halts there only because `done()`, an end at a
/// functional{}() constructor, asks the count, at the pair's points (ruling a8, asked at an end;
/// re-recorded from a strict run stuck at `done()`, then from kk:t397's point alone to the pair,
/// STOPSET: [`COUNT_PAIR_POINTS`]).
fn past_the_step_reading_no_overload_row(
    leaves: &[ExecutionLeaf],
    done: &k_rust_backend::term::Term,
    mode: ReadingMode,
) -> bool {
    matches!(
        leaves,
        [leaf] if leaf.pattern.term == *done
            && !leaf.readings().contains(&OVERLOAD_EQUAL)
            && match mode {
                ReadingMode::Strict => matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                    if names_point(reason, COUNT_PAIR_POINTS)),
                _ => matches!(leaf.halt_reason, HaltReason::Stuck),
            }
    )
}

/// The claims of [`a_claims_not_applicable_verdict_through_an_overloaded_production_asks_the_row`],
/// `ELEMENT` standing for the decomposed pattern and `GROUND` for the element the subject holds:
/// the rule `enter`, `begin() => held(GROUND)`, into the state `held(GROUND)`, which no rule
/// steps; the all-path goal `begin() => got(one())`; and two all-path circularities over
/// `held(ELEMENT)`: `refuted`, `held(ELEMENT) ∧ ¬(X = one()) => got(X)`, whose `requires` reads
/// `X` and is false at the binding `X = one()`, and `covers`, `held(ELEMENT) => got(X)`.
const OVERLOADED_CLAIMS: &str = r#"
  symbol two{}() : SortInt{} [constructor{}(), functional{}()]
  symbol begin{}() : SortExp{} [constructor{}(), functional{}()]
  symbol held{}(SortExp{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  symbol got{}(SortInt{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  alias weakAlwaysFinally{S}(S) : S where weakAlwaysFinally{S}(@X:S) := @X:S []
  axiom{} \rewrites{SortExp{}}(
      \and{SortExp{}}(begin{}(), \top{SortExp{}}()),
      \and{SortExp{}}(held{}(GROUND), \top{SortExp{}}())
  ) [label{}("enter")]
  claim{} \implies{SortExp{}}(
      \and{SortExp{}}(begin{}(), \top{SortExp{}}()),
      weakAlwaysFinally{SortExp{}}(got{}(one{}()))
  ) [label{}("goal")]
  claim{} \implies{SortExp{}}(
      \and{SortExp{}}(held{}(ELEMENT),
        \not{SortExp{}}(\equals{SortInt{}, SortExp{}}(X:SortInt{}, one{}()))),
      weakAlwaysFinally{SortExp{}}(got{}(X:SortInt{}))
  ) [label{}("refuted")]
  claim{} \implies{SortExp{}}(
      \and{SortExp{}}(held{}(ELEMENT), \top{SortExp{}}()),
      weakAlwaysFinally{SortExp{}}(got{}(X:SortInt{}))
  ) [label{}("covers")]
"#;

/// The proof of `definition`'s claim `goal` in `mode`, with the claim labelled `circularity`, if
/// any, as its one circularity.
fn prove_goal(
    definition: &BackendDefinition,
    circularity: Option<&str>,
    mode: ReadingMode,
) -> k_rust_backend::proof::ProofResult {
    let claim = |label: &str| {
        definition
            .reachability_claims()
            .iter()
            .find(|claim| claim.attributes.label.as_deref() == Some(label))
            .unwrap_or_else(|| panic!("the claim {label} exists"))
    };
    let circularities = circularity.map(claim).into_iter().collect::<Vec<_>>();
    k_rust_backend::proof::prove_claim(
        definition,
        claim("goal"),
        &circularities,
        k_rust_backend::proof::ProofOptions {
            reading_mode: mode,
            ..k_rust_backend::proof::ProofOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .expect("the proof runs")
}

/// overload-uncovered-arguments at a claim's not-applicable verdict (`proof::apply_claim`), as
/// [`a_direct_match_through_an_overloaded_production_asks_the_row`] at a rule's match: the
/// circularity `refuted`, `held(p(X, E)) ∧ ¬(X = one()) => got(X)`, at the state
/// `held(p(one(), a))` the goal's proof reaches from `begin()` in one step, with `p(X, E)` and
/// `p(one(), a)` that test's pattern and element in each family. The match decomposes the two
/// applications of `p` and binds `X = one()`, `E = a`, at which the `requires` is false. That
/// the circularity applies under no other binding, so that the verdict not-applicable holds, is
/// `p`'s injectivity at `(one(), a)`, which no more specific production covers: the row's
/// question. In the family closed by `m` a default proof reads it, keeps the verdict and records
/// overload-equal: no circularity applies, the state has no step, and its leaf is a stuck
/// refutation, `Disproved` (`held(..)` is no instance of `got(one())`). A strict proof takes no
/// reading and withholds the verdict, so the state's leaf is
/// `open(overload-uncovered-arguments)`, attributed to `refuted`, and the proof `Indeterminate`.
/// In the family without `m` the policy picks overload-equal-covered-only, which does not give
/// the injectivity: both proofs end there, the default one taking no reading of the row.
/// Contrasts: the goal's proof with no circularity takes no reading of the row in either family,
/// so the reading above is the verdict's; and `covers`, `held(p(X, E)) => got(X)`, applies by
/// the binding `X = one()`, which suffices whatever other bindings exist, so it asks nothing:
/// every proof is `Proven`, with no reading of the row. (No proof runs outside every reading
/// scope: `prove_claim` always enters one, so that case of `apply_claim`, which answers as a
/// strict proof does, is not reachable from the public API.)
#[test]
fn a_claims_not_applicable_verdict_through_an_overloaded_production_asks_the_row() {
    use k_rust_backend::proof::{ProofLeafOutcome, ProofStatus};
    let claims = |element: &str, ground: &str| {
        OVERLOADED_CLAIMS
            .replace("ELEMENT", element)
            .replace("GROUND", ground)
    };
    let families = [
        (
            "closed",
            overload_family_text_with(
                true,
                &claims("m{}(X:SortInt{}, E:SortInt{})", "m{}(one{}(), one{}())"),
            ),
            "m{}(one{}(), one{}())",
        ),
        (
            "open",
            overload_family_text_with(
                false,
                &claims("l{}(X:SortInt{}, E:SortExp{})", "l{}(one{}(), c{}())"),
            ),
            "l{}(one{}(), c{}())",
        ),
    ];
    for (family, definition, element) in &families {
        let refuted = definition
            .reachability_claims()
            .iter()
            .find(|claim| claim.attributes.label.as_deref() == Some("refuted"))
            .expect("the claim refuted exists");
        assert!(
            !refuted.lhs.constraints.is_empty(),
            "{family}: the requires stays a condition: {refuted:#?}"
        );
        let state = internal_term(definition, &format!("held{{}}({element})"));
        // Re-recorded (OVERREC-4C, k-rust-a8's ruling Q48 (a) of 2026-12-04): decomposing `m`
        // or `l`, the greater of no step, crosses none, so `X = one()` is the only binding as
        // under a free constructor and the verdict not-applicable holds reading no row: both
        // proofs are `Disproved` at the stuck state, the strict one taking nothing. The withheld
        // verdict is no longer reached from these texts (the gap of a pin through the greater of
        // an unwritten step, as at the direct match).
        for (mode, taken) in [
            (ReadingMode::Default, vec![COVERED_OVERLOAD_EQUAL]),
            (ReadingMode::Strict, Vec::new()),
        ] {
            let proof = prove_goal(definition, Some("refuted"), mode);
            assert!(
                proof.status == ProofStatus::Disproved
                    && matches!(
                        proof.leaves.as_slice(),
                        [leaf] if leaf.pattern.term == state
                            && matches!(leaf.outcome, ProofLeafOutcome::Stuck)
                    )
                    && proof.readings == taken,
                "{family}, {mode:?}: {proof:#?}"
            );
        }

        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let alone = prove_goal(definition, None, mode);
            assert!(
                !alone.readings.contains(&OVERLOAD_EQUAL),
                "{family}, no circularity, {mode:?}: {alone:#?}"
            );
            let covered = prove_goal(definition, Some("covers"), mode);
            assert!(
                covered.status == ProofStatus::Proven
                    && !covered.readings.contains(&OVERLOAD_EQUAL),
                "{family}, covers, {mode:?}: {covered:#?}"
            );
        }
    }
}

/// kk:t332-ovl-fun-lhs-int's shape: the constructor `dblExp(Exp)` overloading the function
/// `dblInt(Int)` (the overload axiom `dblExp(inj(K0)) = inj(dblInt(K0))`, `dblInt(one) = two`,
/// `dblInt(two) = four`), the rule `run(dblExp(V)) => done0()` beside `run(X) => done1()`
/// [owise].
fn overloading_constructor_text() -> BackendDefinition {
    overloading_constructor_text_with("")
}

/// [`overloading_constructor_text`] with the sentences `extra` added.
fn overloading_constructor_text_with(extra: &str) -> BackendDefinition {
    let mut sentences = String::from(
        r#"
  sort SortInt{} []
  sort SortExp{} []
  sort SortPgm{} []
  symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
  symbol one{}() : SortInt{} [constructor{}(), functional{}()]
  symbol two{}() : SortInt{} [constructor{}(), functional{}()]
  symbol three{}() : SortInt{} [constructor{}(), functional{}()]
  symbol four{}() : SortInt{} [constructor{}(), functional{}()]
  symbol dblExp{}(SortExp{}) : SortExp{} [anywhere{}(), functional{}(), injective{}()]
  symbol dblInt{}(SortInt{}) : SortInt{} [function{}()]
  symbol run{}(SortExp{}) : SortPgm{} [constructor{}(), functional{}(), injective{}()]
  symbol done0{}() : SortPgm{} [constructor{}(), functional{}()]
  symbol done1{}() : SortPgm{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(Val:SortExp{},
      \equals{SortExp{}, R}(Val:SortExp{}, inj{SortInt{}, SortExp{}}(From:SortInt{})))
      [subsort{SortInt{}, SortExp{}}()]
  axiom{R} \equals{SortExp{}, R}(
      dblExp{}(inj{SortInt{}, SortExp{}}(K0:SortInt{})),
      inj{SortInt{}, SortExp{}}(dblInt{}(K0:SortInt{}))
  ) [symbol-overload{}(dblExp{}(), dblInt{}())]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X:SortInt{}, one{}()), \top{R}())),
      \equals{SortInt{}, R}(dblInt{}(X:SortInt{}), \and{SortInt{}}(two{}(), \top{SortInt{}}()))
  ) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X:SortInt{}, two{}()), \top{R}())),
      \equals{SortInt{}, R}(dblInt{}(X:SortInt{}), \and{SortInt{}}(four{}(), \top{SortInt{}}()))
  ) []
  axiom{} \rewrites{SortPgm{}}(
      \and{SortPgm{}}(run{}(dblExp{}(V:SortExp{})), \top{SortPgm{}}()),
      \and{SortPgm{}}(done0{}(), \top{SortPgm{}}())
  ) [label{}("dbl")]
  axiom{} \rewrites{SortPgm{}}(
      \and{SortPgm{}}(run{}(X:SortExp{}), \top{SortPgm{}}()),
      \and{SortPgm{}}(done1{}(), \top{SortPgm{}}())
  ) [label{}("other"), owise{}()]
"#,
    );
    sentences.push_str(extra);
    load(&sentences)
}

/// overloading-constructor-in-left-side (kk:t332-ovl-fun-lhs-int, default `terms-only`): whether
/// `run(dblExp(V))` matches `run(inj(n))` turns on whether some element of Exp is taken by
/// `dblExp` to `inj(n)`. Under `terms-only` the elements of Exp are those its terms build, so it
/// is whether `dblInt` takes some integer to `n`: `four` is `dblInt(two)`, a match and `done0()`
/// in every reading, and whether `three` is a value of `dblInt` is the function's question. No
/// step krust computes inverts `dblInt`, so krust decides the left side at neither: the run
/// stays at the subject, giving neither `done0()` nor `done1()`, and never `done1()` at `four`,
/// the departing backends' answer, which a refutation by roots would give. `dblExp` here has
/// its one value from `functional{}()` alone (no written one-value sentence), and reading its
/// application as a value's root takes kk:t397's `functional-axiom`: a default run takes it and
/// then stops at the point, open(overloading-constructor-in-left-side); a strict run stops at
/// that same point, which it meets first now that a functional-alone claim is asked where it is
/// used (ANSWERKIND-D): a correct stop, since the match turns on the point, and the leaf is the
/// subject, nothing derived. Neither takes a reading of the overload rows.
#[test]
fn an_overloading_constructor_in_a_left_side_gives_no_value() {
    let definition = overloading_constructor_text();
    for subject in [
        "run{}(inj{SortInt{}, SortExp{}}(four{}()))",
        "run{}(inj{SortInt{}, SortExp{}}(three{}()))",
    ] {
        let term = internal_term(&definition, subject);
        for (mode, taken, stop) in [
            (
                ReadingMode::Default,
                vec![FUNCTIONAL_AXIOM],
                OpenPoint::OVERLOADING_CONSTRUCTOR_IN_LEFT_SIDE,
            ),
            (
                ReadingMode::Strict,
                Vec::new(),
                OpenPoint::OVERLOADING_CONSTRUCTOR_IN_LEFT_SIDE,
            ),
        ] {
            let leaves = run(&definition, subject, mode);
            assert!(
                matches!(
                    leaves.as_slice(),
                    [leaf] if leaf.pattern.term == term
                        && matches!(&leaf.halt_reason, HaltReason::Indeterminate(
                            IndeterminateReason::OpenPoint { points, .. })
                            if *points ==stop)
                        && leaf.readings() == taken
                ),
                "{subject} {mode:?}: {leaves:#?}"
            );
        }
    }
}

/// constructor-overloading-function (kk:t330-ovl-fun-ctor, default `overload-equal`): in
/// [`overloading_constructor_text`] with a constructor `c()` of Exp, that the subject's
/// `dblExp(c())` is not the pattern's `c()` is the constructor's distinctness at an argument
/// `dblInt` does not cover, which `overload-equal` states and `distinct` states too, but only
/// `overload-equal` is the decided reading: a default-mode match refutes the pair and records
/// it, beside kk:t397's `functional-axiom`, by which `dblExp`'s application (one value from
/// `functional{}()` alone) is read as a value's root; a strict one stops at the first of these
/// points, `functional-attribute-meaning`; outside every scope the pair is left undecided.
#[test]
fn a_subjects_overloading_constructor_is_separated_under_overload_equal() {
    let definition = overloading_constructor_text_with(
        "  symbol c{}() : SortExp{} [constructor{}(), functional{}()]\n",
    );
    let pattern = internal_term(&definition, "c{}()");
    let subject = internal_term(&definition, "dblExp{}(c{}())");
    const OVERLOAD_EQUAL: ParameterReading = ParameterReading::at(
        OpenPoint::CONSTRUCTOR_OVERLOADING_FUNCTION,
        "overload-equal",
    );
    let attempt = |mode: Option<ReadingMode>| {
        let scope = mode.map(ReadingScope::enter);
        let result = match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject);
        (
            result,
            scope.map(|scope| (scope.readings(), scope.opened())),
        )
    };
    let (result, recorded) = attempt(Some(ReadingMode::Default));
    assert!(matches!(result, MatchResult::Failed(_)), "{result:?}");
    assert_eq!(
        recorded,
        Some((vec![OVERLOAD_EQUAL, FUNCTIONAL_AXIOM], None))
    );
    let (result, recorded) = attempt(Some(ReadingMode::Strict));
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
    assert_eq!(
        recorded,
        Some((
            Vec::new(),
            Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
        ))
    );
    let (result, recorded) = attempt(None);
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
    assert_eq!(recorded, None);
}

/// kk:t197-overload-ctor's shape: `sumEE(Exp, Exp)` overloading the constructor
/// `sumEI(Exp, Int)`, and the rule `go(sumEE(X, Y)) => done()`. With `written` the overload
/// axiom writes the step as kompile writes it, `sumEE(X, inj(Y)) = sumEI(X, Y)`; without it the
/// axiom writes only its instance at the constructor `two()` of `SortInt`,
/// `sumEE(X, inj(two())) = sumEI(X, two())`, so the step at every other argument is named by
/// the attribute alone, a step the text does not write.
fn covered_overload_text(written: bool) -> BackendDefinition {
    let argument = if written { "Y:SortInt{}" } else { "two{}()" };
    load(&format!(
        r#"
  sort SortInt{{}} []
  sort SortExp{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}(), injective{{}}()]
  symbol one{{}}() : SortInt{{}} [constructor{{}}(), functional{{}}()]
  symbol two{{}}() : SortInt{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol done{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol go{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol sumEE{{}}(SortExp{{}}, SortExp{{}}) : SortExp{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  symbol sumEI{{}}(SortExp{{}}, SortInt{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortExp{{}},
      \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, inj{{SortInt{{}}, SortExp{{}}}}(From:SortInt{{}})))
      [subsort{{SortInt{{}}, SortExp{{}}}}()]
  axiom{{R}} \equals{{SortExp{{}}, R}}(
      sumEE{{}}(X:SortExp{{}}, inj{{SortInt{{}}, SortExp{{}}}}({argument})),
      sumEI{{}}(X:SortExp{{}}, {argument})
  ) [symbol-overload{{}}(sumEE{{}}(), sumEI{{}}())]
  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(go{{}}(sumEE{{}}(X:SortExp{{}}, Y:SortExp{{}})), \top{{SortExp{{}}}}()),
      \and{{SortExp{{}}}}(done{{}}(), \top{{SortExp{{}}}}())
  ) [label{{}}("sum")]
"#
    ))
}

/// overload-covered-arguments (kk:t197-overload-ctor, default `overload-equal`): the rule
/// `go(sumEE(X, Y)) => done()` at `go(sumEI(c(), one()))` applies only by the overload equation
/// `sumEE(c(), inj(one())) = sumEI(c(), one())`, which `distinct` drops. A default run lifts
/// the subject, steps to `done()` and records `overload-equal`; a strict run stops at the point
/// at the subject, taking no reading.
#[test]
fn a_lift_through_a_covered_overload_records_overload_equal() {
    const SUBJECT: &str = "go{}(sumEI{}(c{}(), one{}()))";
    // Over the text whose overload axiom writes the step at `two()` only (OVERREC-4C): the lift
    // at `(c(), one())` is no instance of a sentence of the text.
    for (written, stop) in [
        (false, OpenPoint::OVERLOAD_COVERED_ARGUMENTS),
        // Contrast (k-rust-a8's ruling Q48 (b) of 2026-12-04): with the step written as kompile
        // writes it, the lift is the sentence's instance and asks no covered row; the strict
        // run's stop is `sumEE`'s rigidity, by `functional{}()` alone (kk:t397).
        (true, OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING),
    ] {
        let definition = covered_overload_text(written);
        let done = internal_term(&definition, "done{}()");
        let subject = internal_term(&definition, SUBJECT);
        // The default run lists the reading in both texts: the load records it wherever a
        // constructor overloads a constructor (`BackendDefinition::load_readings`, interim).
        let leaves = run(&definition, SUBJECT, ReadingMode::Default);
        assert!(
            matches!(
                leaves.as_slice(),
                [leaf] if leaf.pattern.term == done
                    && leaf.readings().contains(&COVERED_OVERLOAD_EQUAL)
            ),
            "{written}: {leaves:#?}"
        );
        let strict = run(&definition, SUBJECT, ReadingMode::Strict);
        assert!(
            matches!(
                strict.as_slice(),
                [leaf] if leaf.pattern.term == subject
                    && matches!(&leaf.halt_reason, HaltReason::Indeterminate(
                        IndeterminateReason::OpenPoint { points, .. })
                        if *points == stop)
                    && leaf.readings().is_empty()
            ),
            "{written}: {strict:#?}"
        );
    }
}

/// A `Set` cell collection `<xs>` of `<x>` instances (`x()` and `y()`), with the written subsort
/// sentences `XCell < XCellSet`, `XCell < KItem` and `XCellSet < KItem`, the F1 sentence of the
/// total element symbol `cellSetItem` (so a one-instance set has a value whether or not the hook
/// carries, `SetSortKind::element_open_point`), and rules that write a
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
  axiom{R} \exists{R}(Val:SortXCell{}, \equals{SortXCell{}, R}(Val:SortXCell{}, x{}())) []
  axiom{R} \exists{R}(Val:SortXCell{}, \equals{SortXCell{}, R}(Val:SortXCell{}, y{}())) []
  axiom{R} \exists{R}(Val:SortXsCell{}, \equals{SortXsCell{}, R}(Val:SortXsCell{}, xs{}(K0:SortXCellSet{}))) []
  hooked-sort SortXCellSet{}
    [hook{}("SET.Set"), unit{}(cellSetUnit{}()), element{}(cellSetItem{}()),
     concat{}(cellSetConcat{}())]
  hooked-symbol cellSetUnit{}() : SortXCellSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol cellSetItem{}(SortXCell{}) : SortXCellSet{}
    [function{}(), total{}(), hook{}("SET.element")]
  axiom{R} \exists{R}(Val:SortXCellSet{}, \equals{SortXCellSet{}, R}(Val:SortXCellSet{}, cellSetItem{}(K0:SortXCell{}))) []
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
/// from `take(inj{XCell, XCellSet}(x()))` to `got(x())`. Each in both reading modes, reading no
/// row (the ends ask only the count: [`steps_to_an_end_asking_only_the_count`]). Contrast: `take` of the collection of two instances is stuck, its left side refuted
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
        // The steps read no row; their ends ask the count (ruling a8; re-recorded from no
        // reading in both modes).
        assert!(
            steps_to_an_end_asking_only_the_count(&definition, "put{}(x{}())", &done, mode),
            "{mode:?}"
        );
        assert!(
            steps_to_an_end_asking_only_the_count(
                &definition,
                "take{}(inj{SortXCell{}, SortXCellSet{}}(x{}()))",
                &got,
                mode
            ),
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
  axiom{R} \exists{R}(Val:SortIdCell{}, \equals{SortIdCell{}, R}(Val:SortIdCell{}, ida{}())) []
  axiom{R} \exists{R}(Val:SortIdCell{}, \equals{SortIdCell{}, R}(Val:SortIdCell{}, idb{}())) []
  axiom{R} \exists{R}(Val:SortBalCell{}, \equals{SortBalCell{}, R}(Val:SortBalCell{}, bal{}())) []
  axiom{R} \exists{R}(Val:SortAcctCell{}, \equals{SortAcctCell{}, R}(Val:SortAcctCell{}, acct{}(K0:SortIdCell{}, K1:SortBalCell{}))) []
  axiom{R} \exists{R}(Val:SortAcctsCell{}, \equals{SortAcctsCell{}, R}(Val:SortAcctsCell{}, accts{}(K0:SortAcctCellMap{}))) []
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
    assert!(
        kept(&two),
        "two key equations: no one key, the injection is kept"
    );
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
    assert!(matches!(other_key, MatchResult::Failed(_)), "{other_key:?}");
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
        // The step reads no row; its end `key(ida())` asks the count (ruling a8; re-recorded
        // from no reading in both modes).
        assert!(
            steps_to_an_end_asking_only_the_count(
                &definition,
                &format!("keyof{{}}({injected})"),
                &key,
                mode
            ),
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
  axiom{R} \exists{R}(Val:SortItemCell{}, \equals{SortItemCell{}, R}(Val:SortItemCell{}, a{}())) []
  axiom{R} \exists{R}(Val:SortItemCell{}, \equals{SortItemCell{}, R}(Val:SortItemCell{}, b{}())) []
  axiom{R} \exists{R}(Val:SortItemsCell{}, \equals{SortItemsCell{}, R}(Val:SortItemsCell{}, items{}(K0:SortItemCellList{}))) []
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
/// `take(inj{ItemCell, ItemCellList}(a()))` to `got(a())`, in both modes, reading no row (the
/// ends ask only the count: [`steps_to_an_end_asking_only_the_count`]).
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
        // The steps read no row; their ends ask the count (ruling a8; re-recorded from no
        // reading in both modes).
        assert!(
            steps_to_an_end_asking_only_the_count(
                &definition,
                "put{}(a{}())",
                &internal_term(&definition, &format!("done{{}}({one})")),
                mode
            ),
            "{mode:?}"
        );
    }
    // `take` starts from the list of the one instance, whose value K's text does not state at a
    // List cell collection's sort: t405 [ruling.kore] (5) states the SET and MAP hooks there,
    // not the LIST hooks, and `itemListItem` has no F1 sentence (kk:t207-hook-result-sort (6)).
    // It is one list under the reading `hook-carries` of hook-at-declared-sort, which a
    // default-mode run takes and records beside the end's count (re-recorded, a8 Q74; was the
    // count alone).
    let hook_carries = ParameterReading {
        parameter: "hook-at-declared-sort",
        reading: "hook-carries",
    };
    let got = internal_term(&definition, "got{}(a{}())");
    let default = run(
        &definition,
        &format!("take{{}}({injected})"),
        ReadingMode::Default,
    );
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if leaf.pattern.term == got
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == [ONE_VALUE, FUNCTIONAL_AXIOM, hook_carries]
                && leaf.diagnostics.len() == 3
        ),
        "Default"
    );
    // A strict run withholds that reading and reaches the same end, where it halts at the
    // count's points as before: the start's value is no step's condition here.
    assert!(
        steps_to_an_end_asking_only_the_count(
            &definition,
            &format!("take{{}}({injected})"),
            &got,
            ReadingMode::Strict
        ),
        "Strict"
    );
    // Contrast: two instances.
    let two = "itemListConcat{}(itemListItem{}(a{}()), itemListItem{}(b{}()))";
    assert_ne!(
        internal_term(&definition, injected),
        internal_term(&definition, two)
    );
    // The list of two instances is a concatenation at a List cell collection's sort, which K's
    // text does not state either (t207 (6)): a default-mode run records `hook-carries` at the
    // stuck start (re-recorded, a8 Q74; was no reading); a strict run is stuck with none.
    let stuck = format!("take{{}}({two})");
    let stuck_term = internal_term(&definition, &stuck);
    let ends = |mode| {
        run(&definition, &stuck, mode)
            .into_iter()
            .map(|leaf| {
                (
                    matches!(leaf.halt_reason, HaltReason::Stuck),
                    leaf.pattern.term == stuck_term,
                    leaf.readings().to_vec(),
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        ends(ReadingMode::Default),
        vec![(true, true, vec![hook_carries])],
        "Default"
    );
    assert_eq!(
        ends(ReadingMode::Strict),
        vec![(true, true, vec![])],
        "Strict"
    );
}

/// kk:t796-binder-middle-nonterminals' production `syntax Exp ::= "let" KVar "=" Exp "in" Exp
/// [binder]`, a binder of three nonterminals, and the rule `go(B) => done(B[REPLACEMENT /
/// VARIABLE])`, whose substitution a step computes at the body the run starts from.
fn binder_middle_text(replacement: &str, variable: &str) -> BackendDefinition {
    let application = subst_one("B:SortExp{}", replacement, variable);
    load(&format!(
        r#"
  hooked-sort SortKVar{{}} [hook{{}}("KVAR.KVar"), hasDomainValues{{}}()]
  sort SortExp{{}} []
  sort SortC{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortExp{{}},
      \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, inj{{SortKVar{{}}, SortExp{{}}}}(From:SortKVar{{}})))
      [subsort{{SortKVar{{}}, SortExp{{}}}}()]
  symbol letE{{}}(SortKVar{{}}, SortExp{{}}, SortExp{{}}) : SortExp{{}}
    [constructor{{}}(), functional{{}}(), injective{{}}(), binder{{}}()]
  hooked-symbol substOne{{}}(SortExp{{}}, SortExp{{}}, SortKVar{{}}) : SortExp{{}}
    [function{{}}(), hook{{}}("SUBSTITUTION.substOne")]
  symbol go{{}}(SortExp{{}}) : SortC{{}} [constructor{{}}()]
  symbol done{{}}(SortExp{{}}) : SortC{{}} [constructor{{}}()]
  axiom{{}} \rewrites{{SortC{{}}}}(
      \and{{SortC{{}}}}(go{{}}(B:SortExp{{}}), \top{{SortC{{}}}}()),
      \and{{SortC{{}}}}(done{{}}({application}), \top{{SortC{{}}}}())
  ) [label{{}}("subst")]
"#
    ))
}

/// The `KVar` token `name`.
fn kvar_token(name: &str) -> String {
    format!(r#"\dv{{SortKVar{{}}}}("{name}")"#)
}

/// The `KVar` token `name` at the sort `Exp`.
fn exp_var(name: &str) -> String {
    format!("inj{{SortKVar{{}}, SortExp{{}}}}({})", kvar_token(name))
}

/// `let NAME = MIDDLE in BODY`.
fn let_in(name: &str, middle: &str, body: &str) -> String {
    format!("letE{{}}({}, {middle}, {body})", kvar_token(name))
}

/// `T[A / B]`.
fn subst_one(body: &str, replacement: &str, variable: &str) -> String {
    format!(
        "substOne{{}}({body}, {replacement}, {})",
        kvar_token(variable)
    )
}

/// `go(BODY)`.
fn go(body: &str) -> String {
    format!("go{{}}({body})")
}

/// The leaves of the run of `definition` from `go(body)` in reading mode `mode`, evaluated as
/// an execution: the names `substOne` gives under a binder are the class `fresh-name`, which
/// only an execution takes (`builtin::chosen_value`).
fn executing(definition: &BackendDefinition, body: &str, mode: ReadingMode) -> Vec<ExecutionLeaf> {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, &go(body)),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            evaluation: k_rust_backend::evaluation::EvaluationMode::Execution,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves
}

/// Whether `reason` is the point `point`.
fn names_point(reason: &IndeterminateReason, point: &str) -> bool {
    matches!(
        reason,
        IndeterminateReason::OpenPoint { points, .. } if points.to_string() == point
    )
}

/// The open set a strict run naming neither reading stops at where an end's count is of a
/// `functional{}()` constructor no one-value sentence speaks of (or one t400's reader's test
/// selects): kk:t397's `functional-attribute-meaning` and kk:t400's
/// `constructor-term-value-count` jointly, either reading giving the count (ruling a8,
/// 2026-12-02; STOPSET: a stop names its whole set), as [`names_point`] compares it.
const COUNT_PAIR_POINTS: &str = "functional-attribute-meaning, constructor-term-value-count";

/// binder-middle-variable-position (kk:t796-binder-middle-nonterminals, point kvar-position,
/// decided variable-last): `(let x = x in x)[y / x]`. The middle `x` lies outside the bound term
/// and is replaced, the last is bound and kept; which argument is the KVar decides the value
/// (`variable-first` gives the term unchanged). A default-mode run takes `variable-last`,
/// records it beside substitution-variable-position's `variable-last`, on which the point rests
/// (its registry row's members), and steps to `done(let x = y in x)`; a strict run stops before
/// the step at the point. Moved: krust gave the value with no record and a strict run stepped too (ticket
/// krust-binder-middle-substitution).
#[test]
fn a_binder_middle_substitution_records_its_variable_position() {
    let body = let_in("x", &exp_var("x"), &exp_var("x"));
    let definition = binder_middle_text(&exp_var("y"), "x");
    let replaced = internal_term(
        &definition,
        &format!("done{{}}({})", let_in("x", &exp_var("y"), &exp_var("x"))),
    );
    let default = executing(&definition, &body, ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if leaf.pattern.term == replaced
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == binder_middle_readings()
        ),
        "{default:#?}"
    );
    let strict = executing(&definition, &body, ReadingMode::Strict);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, &go(&body))
                && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                    if names_point(reason, "binder-middle-variable-position"))
                && leaf.readings().is_empty()
        ),
        "{strict:#?}"
    );
}

/// The capture case of kk:t796-binder-middle-nonterminals' point middle-scope:
/// `(let y = x in y)[y / x]`, the replacement `y` landing in the middle nonterminal and holding
/// the binder's bound variable free. The point is settled by its text (`middle-free`, KCore's
/// rel51 dropped the row binder-middle-capture): the middle lies outside the bound term, so the
/// inserted `y` stays free and nothing is renamed. That value rests only on which argument is
/// the KVar: a default-mode run takes `variable-last` (binder-middle-variable-position's, and
/// substitution-variable-position's, on which that rests), records those two and no reading of
/// middle-scope, and steps to `done(let y = y in y)`; a strict run stops before the step at
/// binder-middle-variable-position, the row the value rests on (`variable-first` leaves the
/// term unchanged). Moved: krust gave `let y = y in y` with no record and a strict run stepped
/// to it (ticket krust-binder-middle-substitution); then the default-mode run recorded the row's
/// `rest`, stuck on the application, and the strict run stopped at binder-middle-capture; then,
/// from KCore's rel51, the default-mode run refused the application naming ticket
/// krust-rel51-pending-binder-middle-capture (cause: the ticket's follow-up computes the text's
/// value).
#[test]
fn a_binder_middle_capture_keeps_the_inserted_variable_free() {
    let body = let_in("y", &exp_var("x"), &exp_var("y"));
    let definition = binder_middle_text(&exp_var("y"), "x");
    let text_value = internal_term(
        &definition,
        &format!("done{{}}({})", let_in("y", &exp_var("y"), &exp_var("y"))),
    );
    let strict = executing(&definition, &body, ReadingMode::Strict);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, &go(&body))
                && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                    if names_point(reason, "binder-middle-variable-position"))
                && leaf.readings().is_empty()
        ),
        "{strict:#?}"
    );
    let default = executing(&definition, &body, ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if leaf.pattern.term == text_value
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == binder_middle_readings()
        ),
        "{default:#?}"
    );
}

/// What a default run's final `done(let ..)` records past a substitution resting on
/// binder-middle-variable-position: its `variable-last` and substitution-variable-position's,
/// and, the final being an end at the constructor `done` the rule wrote, its count, `one-value`
/// (kk:t400, asked at an end, ruling a8, 2026-12-02; `done` carries no `functional{}()`), sorted.
/// The `letE` term under it is the substitution's value, which the rule did not write: a
/// function's value owes nothing (T400-BOUND, kk:t244 (5)), so kk:t397's `functional-axiom` at
/// `letE` is not read. Re-recorded twice: the end asks the count (ruling a8), then T400-BOUND
/// dropped `letE`'s pair.
fn binder_middle_readings() -> Vec<ParameterReading> {
    vec![
        ParameterReading {
            parameter: "binder-middle-variable-position",
            reading: "variable-last",
        },
        ONE_VALUE,
        SUBSTITUTION_VARIABLE_LAST,
    ]
}

/// The reading `substitution-variable-position#variable-last`.
const SUBSTITUTION_VARIABLE_LAST: ParameterReading = ParameterReading {
    parameter: "substitution-variable-position",
    reading: "variable-last",
};

/// substitution-variable-position (kk:t476-substitution-capture-aware, point kvar-position,
/// decided variable-last): `x[y / x]` is `y` under `variable-last` and `x` under
/// `variable-first`. A default-mode run takes `variable-last`, records it, and steps to
/// `done(y)`; a strict run stops before the step at the point. Moved: krust gave `y` with no
/// record and a strict run stepped too (ticket krust-substitution-variable-position). Contrast:
/// where neither `KVar` occurs free in the body the readings agree and no row is read, as at
/// `(let x = w in x)[y / x]` (below).
#[test]
fn a_substitution_records_its_variable_position() {
    let body = exp_var("x");
    let definition = binder_middle_text(&exp_var("y"), "x");
    let replaced = internal_term(&definition, &format!("done{{}}({})", exp_var("y")));
    let default = executing(&definition, &body, ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            // The final `done(y)`, an end at the constructor `done`, also records `one-value`
            // (ruling a8; re-recorded).
            [leaf] if leaf.pattern.term == replaced
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == [ONE_VALUE, SUBSTITUTION_VARIABLE_LAST]
        ),
        "{default:#?}"
    );
    let strict = executing(&definition, &body, ReadingMode::Strict);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, &go(&body))
                && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                    if names_point(reason, "substitution-variable-position"))
                && leaf.readings().is_empty()
        ),
        "{strict:#?}"
    );
}

/// Contrast: `(let x = w in x)[y / x]`, whose middle holds neither `x` nor `y`, is the same
/// middle under every reading of binder-middle-variable-position, so the step reads no row
/// of kk:t796-binder-middle-nonterminals: both modes step to `done(let x = w in x)` and record
/// no row of it. The final, an end at the constructor `done` the rule wrote, rests on its count
/// (ruling a8, asked at an end; re-recorded): default records `one-value` alone (the `letE`
/// under `done` is the substitution's value, which owes nothing: T400-BOUND, re-recorded), and a
/// strict run halts at that final, past the step, at the count's point, not before the step.
#[test]
fn a_binder_middle_holding_neither_kvar_reads_no_row() {
    let body = let_in("x", &exp_var("w"), &exp_var("x"));
    let definition = binder_middle_text(&exp_var("y"), "x");
    let unchanged = internal_term(&definition, &format!("done{{}}({body})"));
    let default = executing(&definition, &body, ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if leaf.pattern.term == unchanged
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == [ONE_VALUE]
        ),
        "{default:#?}"
    );
    let strict = executing(&definition, &body, ReadingMode::Strict);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if leaf.pattern.term == unchanged
                && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                    if names_point(reason, "constructor-term-value-count"))
                && leaf.readings().is_empty()
        ),
        "{strict:#?}"
    );
}

/// The rule `go(B) => done(padLeftBytes(B, LENGTH, 0))`.
fn pad_text(length: &str) -> BackendDefinition {
    load(&format!(
        r#"
  hooked-sort SortBytes{{}} [hook{{}}("BYTES.Bytes"), hasDomainValues{{}}()]
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortC{{}} []
  hooked-symbol padLeft{{}}(SortBytes{{}}, SortInt{{}}, SortInt{{}}) : SortBytes{{}}
    [function{{}}(), hook{{}}("BYTES.padLeft")]
  symbol go{{}}(SortBytes{{}}) : SortC{{}} [constructor{{}}()]
  symbol done{{}}(SortBytes{{}}) : SortC{{}} [constructor{{}}()]
  axiom{{}} \rewrites{{SortC{{}}}}(
      \and{{SortC{{}}}}(go{{}}(B:SortBytes{{}}), \top{{SortC{{}}}}()),
      \and{{SortC{{}}}}(done{{}}(padLeft{{}}(B:SortBytes{{}}, \dv{{SortInt{{}}}}("{length}"),
        \dv{{SortInt{{}}}}("0"))), \top{{SortC{{}}}}())
  ) [label{{}}("pad")]
"#
    ))
}

/// bytes-pad-added-length (kk:t181-pad-at-least, decided fewest): `padLeftBytes(b"ab", 4, 0)`
/// and `padLeftBytes(b"ab", 2, 0)`. Every reading gives a padding of `ab` with 0 to at least the
/// length; `fewest` adds the fewest bytes, none at the second, while `at-least` and `rest` admit
/// a longer padding at both. A default-mode run takes `fewest`, records it, and steps to
/// `done(b"\x00\x00ab")` and `done(b"ab")`; a strict run stops before the step at the point.
/// Moved: krust gave `fewest`'s padding with no record and a strict run stepped too (ticket
/// krust-bytes-pad-fewest).
#[test]
fn a_pad_records_the_fewest_added_bytes() {
    for (length, padded) in [("4", r"\x00\x00ab"), ("2", "ab")] {
        let definition = pad_text(length);
        let start = r#"go{}(\dv{SortBytes{}}("ab"))"#;
        let done = internal_term(
            &definition,
            &format!(r#"done{{}}(\dv{{SortBytes{{}}}}("{padded}"))"#),
        );
        let default = run(&definition, start, ReadingMode::Default);
        assert!(
            matches!(
                default.as_slice(),
                [leaf] if leaf.pattern.term == done
                    && matches!(leaf.halt_reason, HaltReason::Stuck)
                    // The final `done(..)`, an end at the constructor `done`, also records
                    // `one-value` (ruling a8; re-recorded).
                    && leaf.readings() == [
                        ParameterReading {
                            parameter: "bytes-pad-added-length",
                            reading: "fewest",
                        },
                        ONE_VALUE,
                    ]
            ),
            "{length}: {default:#?}"
        );
        let strict = run(&definition, start, ReadingMode::Strict);
        assert!(
            matches!(
                strict.as_slice(),
                [leaf] if leaf.pattern.term == internal_term(&definition, start)
                    && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                        if names_point(reason, "bytes-pad-added-length"))
                    && leaf.readings().is_empty()
            ),
            "{length}: {strict:#?}"
        );
    }
}

/// The leaves of the run of `definition` from `initial` in reading mode `mode`, whose start's
/// content rests on `start_readings` (`ExecutionOptions::start_readings`).
fn run_from_start(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
    start_readings: &[ParameterReading],
) -> Vec<ExecutionLeaf> {
    run_from_start_under(
        definition,
        initial,
        mode,
        start_readings,
        k_rust_backend::open_point::NamedReadings::default(),
    )
}

/// [`run_from_start`] under the named readings `named` (`ExecutionOptions::named_readings`).
fn run_from_start_under(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
    start_readings: &[ParameterReading],
    named: k_rust_backend::open_point::NamedReadings,
) -> Vec<ExecutionLeaf> {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            start_readings: start_readings.to_vec(),
            named_readings: named,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves
}

/// start-counter (kk:t439-kompiled-start, decided initializer-value): a kompiled definition's
/// admitted start writes its `<generatedCounter>` content as the counter cell's initializer
/// equation states it, and that start is one configuration only under `initializer-value`
/// (under `counter-unstated` it is a set of states, one per counter value). Every path begins at
/// that content, so the start is the first work that rests on the reading: a default-mode run
/// takes `initializer-value`, records it on every leaf, and steps `go` to `done`; a strict run
/// stops at the start, before any step, at `open(start-counter)`, taking no reading. Moved:
/// krun took the reading with no record (the admitted start's record was read by no run) and a
/// strict run stepped too (ticket krust-start-counter-reading). Contrast: a start whose content
/// rests on no reading (a request's own pattern) records nothing and a strict run steps.
#[test]
fn a_start_whose_counter_rests_on_its_reading_records_it() {
    let definition = load(
        r#"
  sort SortC{} []
  symbol go{}() : SortC{} [constructor{}(), functional{}()]
  symbol done{}() : SortC{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(go{}(), \top{SortC{}}()),
      \and{SortC{}}(done{}(), \top{SortC{}}())
  ) [label{}("step")]
"#,
    );
    let (start, done) = ("go{}()", internal_term(&definition, "done{}()"));
    let counter = [k_rust_backend::open_point::START_COUNTER_INITIALIZER_VALUE];
    // The end `done()`, at a functional{}() constructor, also asks the count: default records
    // its pair beside the start's reading, and a strict run that gets past the start halts there
    // at the count's point (kk:t400 and kk:t397 asked at an end, ruling a8; re-recorded).
    let ended = [ONE_VALUE, FUNCTIONAL_AXIOM, counter[0]];
    let default = run_from_start(&definition, start, ReadingMode::Default, &counter);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if leaf.pattern.term == done
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings() == ended
        ),
        "{default:#?}"
    );
    let strict = run_from_start(&definition, start, ReadingMode::Strict, &counter);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, start)
                && matches!(&leaf.halt_reason, HaltReason::Simplification(
                    k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. })
                    if points.to_string() =="start-counter")
                && leaf.readings().is_empty()
        ),
        "{strict:#?}"
    );
    // Granted: a strict run under the named reading start-counter=initializer-value takes it at
    // the start and steps on, recording it; it is the start the default run takes. It steps to
    // `done()` and halts there at the count's points (the pair, STOPSET), not granted either.
    let granted = k_rust_backend::open_point::NamedReadings::from_ids(&[
        k_rust_backend::open_point::Parameter::named("start-counter")
            .unwrap()
            .reading_id("initializer-value"),
    ])
    .unwrap();
    let strict_granted =
        run_from_start_under(&definition, start, ReadingMode::Strict, &counter, granted);
    assert!(
        matches!(
            strict_granted.as_slice(),
            [leaf] if leaf.pattern.term == done
                && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                    if names_point(reason, COUNT_PAIR_POINTS))
                && leaf.readings() == counter
        ),
        "{strict_granted:#?}"
    );
    // Contrast: the written start rests on no reading; both modes step past it to `done()`,
    // whose end asks only the count.
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert!(
            steps_to_an_end_asking_only_the_count(&definition, start, &done, mode),
            "{mode:?}: {:#?}",
            run_from_start(&definition, start, mode, &[])
        );
    }
    // A search from that start answers the point alike: in default mode its final state records
    // the reading, and in strict mode the initial state is incomplete at open(start-counter).
    let search = |mode| {
        search_graph(
            &definition,
            Pattern {
                term: internal_term(&definition, start),
                constraints: Vec::new(),
            },
            SearchOptions {
                search_type: SearchType::Final,
                reading_mode: mode,
                start_readings: counter.to_vec(),
                ..SearchOptions::default()
            },
        )
    };
    let default = search(ReadingMode::Default);
    assert!(
        matches!(
            default.states.as_slice(),
            [state] if state.pattern.term == done
                && k_rust_backend::diagnostic::parameter_readings(&state.diagnostics) == ended
        ) && default.incomplete.is_empty(),
        "{default:#?}"
    );
    let strict = search(ReadingMode::Strict);
    assert!(
        strict.states.is_empty()
            && matches!(
                strict.incomplete.as_slice(),
                [IncompleteSearch::Simplification {
                    error: k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                    ..
                }] if points.to_string() =="start-counter"
            ),
        "{strict:#?}"
    );
}

/// A text whose byte order at `Bytes2Int` and `Int2Bytes` is the symbol `order`, declared with
/// the attributes `marks` beside `constructor{}()`, and whose signedness is `Unsigned` with both
/// of its marks: the rules `go(B) => done(Bytes2Int(B, order, Unsigned))` and
/// `put(I) => wrote(Int2Bytes(2, I, order))`.
fn constant_text(order: &str, marks: &str) -> BackendDefinition {
    load(&format!(
        r#"
  hooked-sort SortBytes{{}} [hook{{}}("BYTES.Bytes"), hasDomainValues{{}}()]
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortC{{}} []
  sort SortEndianness{{}} []
  sort SortSignedness{{}} []
  symbol {order}{{}}() : SortEndianness{{}} [constructor{{}}(){marks}]
  symbol LblunsignedBytes{{}}() : SortSignedness{{}}
    [constructor{{}}(), symbol'Kywd'{{}}("unsignedBytes")]
  hooked-symbol bytes2Int{{}}(SortBytes{{}}, SortEndianness{{}}, SortSignedness{{}}) : SortInt{{}}
    [function{{}}(), total{{}}(), hook{{}}("BYTES.bytes2int")]
  hooked-symbol int2Bytes{{}}(SortInt{{}}, SortInt{{}}, SortEndianness{{}}) : SortBytes{{}}
    [function{{}}(), total{{}}(), hook{{}}("BYTES.int2bytes")]
  symbol go{{}}(SortBytes{{}}) : SortC{{}} [constructor{{}}()]
  symbol done{{}}(SortInt{{}}) : SortC{{}} [constructor{{}}()]
  symbol put{{}}(SortInt{{}}) : SortC{{}} [constructor{{}}()]
  symbol wrote{{}}(SortBytes{{}}) : SortC{{}} [constructor{{}}()]
  axiom{{}} \rewrites{{SortC{{}}}}(
      \and{{SortC{{}}}}(go{{}}(B:SortBytes{{}}), \top{{SortC{{}}}}()),
      \and{{SortC{{}}}}(done{{}}(bytes2Int{{}}(B:SortBytes{{}}, {order}{{}}(), LblunsignedBytes{{}}())),
        \top{{SortC{{}}}}())
  ) [label{{}}("go")]
  axiom{{}} \rewrites{{SortC{{}}}}(
      \and{{SortC{{}}}}(put{{}}(I:SortInt{{}}), \top{{SortC{{}}}}()),
      \and{{SortC{{}}}}(wrote{{}}(int2Bytes{{}}(\dv{{SortInt{{}}}}("2"), I:SortInt{{}}, {order}{{}}())),
        \top{{SortC{{}}}}())
  ) [label{{}}("put")]
"#
    ))
}

const BY_ID: ParameterReading = ParameterReading {
    parameter: "hook-constant-recognition",
    reading: "by-id",
};

/// The starts of [`constant_text`] with `LbllittleEndianBytes`, the right sides their rules
/// write (the hook application unevaluated, where a strict run halts), and their ends where the
/// byte order is `LE`: `Bytes2Int(b"\x01\x02", LE, Unsigned)` is 513, and `Int2Bytes(2, 513, LE)`
/// is `b"\x01\x02"`.
const LE_CONVERSIONS: [(&str, &str, &str); 2] = [
    (
        r#"go{}(\dv{SortBytes{}}("\x01\x02"))"#,
        r#"done{}(bytes2Int{}(\dv{SortBytes{}}("\x01\x02"), LbllittleEndianBytes{}(),
            LblunsignedBytes{}()))"#,
        r#"done{}(\dv{SortInt{}}("513"))"#,
    ),
    (
        r#"put{}(\dv{SortInt{}}("513"))"#,
        r#"wrote{}(int2Bytes{}(\dv{SortInt{}}("2"), \dv{SortInt{}}("513"),
            LbllittleEndianBytes{}()))"#,
        r#"wrote{}(\dv{SortBytes{}}("\x01\x02"))"#,
    ),
];

/// hook-constant-recognition (kk:t790-hook-constant-recognition, decided by-id), where the byte
/// order's two marks agree: `LbllittleEndianBytes` written `symbol'Kywd'{}("littleEndianBytes")`,
/// as kompile writes it. Every reading recognises it as `LE`, so nothing rests on the row: both
/// modes step to `done(513)` (`b"\x01\x02"` little-endian, unsigned) and `wrote(b"\x01\x02")`,
/// with no reading of the row recorded. Those ends, constructor terms, ask the count (kk:t400,
/// asked at an end, ruling a8; re-recorded from no reading in both modes): a default run records
/// `one-value` alone, and a strict run reaches the same end and halts there at the count's
/// point, not at the recognition's.
#[test]
fn an_agreeing_constant_records_no_recognition() {
    let definition = constant_text(
        "LbllittleEndianBytes",
        r#", symbol'Kywd'{}("littleEndianBytes")"#,
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        for (start, _, end) in LE_CONVERSIONS {
            let leaves = run(&definition, start, mode);
            let at_end = |leaf: &ExecutionLeaf| match mode {
                ReadingMode::Strict => {
                    matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                        if names_point(reason, "constructor-term-value-count"))
                        && leaf.readings().is_empty()
                }
                _ => {
                    matches!(leaf.halt_reason, HaltReason::Stuck) && leaf.readings() == [ONE_VALUE]
                }
            };
            assert!(
                matches!(
                    leaves.as_slice(),
                    [leaf] if leaf.pattern.term == internal_term(&definition, end) && at_end(leaf)
                ),
                "{mode:?} {start}: {leaves:#?}"
            );
        }
    }
}

/// hook-constant-recognition (kk:t790-hook-constant-recognition, decided by-id), where the byte
/// order's two marks part: `LbllittleEndianBytes` written with the keyword of `BE`, or with no
/// keyword. By id it is `LE`; by its keyword it is `BE`, or no byte order. A default-mode run
/// takes `by-id`, records it, and steps by `LE` to `done(513)` and `wrote(b"\x01\x02")`; a
/// strict run stops at the point, simplifying the step's right side. Moved: krust gave `by-id`'s
/// value with no record and a strict run stepped too (ticket krust-hook-constant-recognition).
#[test]
fn a_parting_constant_records_its_recognition_by_id() {
    for marks in [r#", symbol'Kywd'{}("bigEndianBytes")"#, ""] {
        let definition = constant_text("LbllittleEndianBytes", marks);
        for (start, stepped, end) in LE_CONVERSIONS {
            let default = run(&definition, start, ReadingMode::Default);
            // The end, a constructor term, also records `one-value` (kk:t400 asked at an end,
            // ruling a8; re-recorded).
            assert!(
                matches!(
                    default.as_slice(),
                    [leaf] if leaf.pattern.term == internal_term(&definition, end)
                        && matches!(leaf.halt_reason, HaltReason::Stuck)
                        && leaf.readings() == [ONE_VALUE, BY_ID]
                ),
                "{marks:?} {start}: {default:#?}"
            );
            let strict = run(&definition, start, ReadingMode::Strict);
            assert!(
                matches!(
                    strict.as_slice(),
                    [leaf] if leaf.pattern.term == internal_term(&definition, stepped)
                        && stops_at_recognition(&leaf.halt_reason)
                        && leaf.readings().is_empty()
                ),
                "{marks:?} {start}: {strict:#?}"
            );
        }
        // At `.Bytes` the point is met beside bytes-to-int-empty, both read together: a
        // default-mode run records `zero` and `by-id` and steps to `done(0)`, whose end records
        // `one-value` (ruling a8; re-recorded).
        let start = r#"go{}(\dv{SortBytes{}}(""))"#;
        let default = run(&definition, start, ReadingMode::Default);
        let zero = ParameterReading {
            parameter: "bytes-to-int-empty",
            reading: "zero",
        };
        assert!(
            matches!(
                default.as_slice(),
                [leaf] if leaf.pattern.term
                        == internal_term(&definition, r#"done{}(\dv{SortInt{}}("0"))"#)
                    && leaf.readings().len() == 3
                    && leaf.readings().contains(&ONE_VALUE)
                    && leaf.readings().contains(&BY_ID)
                    && leaf.readings().contains(&zero)
            ),
            "{marks:?} .Bytes: {default:#?}"
        );
        let strict = run(&definition, start, ReadingMode::Strict);
        assert!(
            matches!(
                strict.as_slice(),
                [leaf] if matches!(&leaf.halt_reason, HaltReason::Simplification(
                    k_rust_backend::simplify::SimplificationError::OpenPoint { .. }))
                    && leaf.readings().is_empty()
            ),
            "{marks:?} .Bytes: {strict:#?}"
        );
    }
}

/// hook-constant-recognition, where the marks part the other way: a symbol `myOrder` written
/// with the keyword of `LE`. By id it is no byte order, so krust computes nothing at
/// `Bytes2Int(b"\x01\x02", myOrder, Unsigned)` and leaves it unevaluated; by its keyword it is
/// `LE`. That krust gives no value rests on `by-id` too: a default-mode run records it, and a
/// strict run stops at the point.
#[test]
fn a_keyword_constant_with_another_id_records_its_recognition_by_id() {
    let definition = constant_text("myOrder", r#", symbol'Kywd'{}("littleEndianBytes")"#);
    let start = r#"go{}(\dv{SortBytes{}}("\x01\x02"))"#;
    let default = run(&definition, start, ReadingMode::Default);
    assert!(
        !default.is_empty() && default.iter().all(|leaf| leaf.readings().contains(&BY_ID)),
        "{default:#?}"
    );
    let strict = run(&definition, start, ReadingMode::Strict);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if stops_at_recognition(&leaf.halt_reason) && leaf.readings().is_empty()
        ),
        "{strict:#?}"
    );
}

/// Whether a strict run halted at hook-constant-recognition's point, met while simplifying the
/// step's right side (the leaf holds that right side, the hook application unevaluated).
fn stops_at_recognition(halt: &HaltReason) -> bool {
    matches!(halt, HaltReason::Simplification(
        k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. })
        if points.to_string() =="hook-constant-recognition")
}

/// The function equations of `requires_equation_text`: for each head `h`, `h(X) = done()` at
/// priority 50 under the condition slot `requires` and `h(X) = other()` at priority 60, which
/// gives the value where the first does not apply.
fn requires_equations(head: &str, requires: &str) -> String {
    format!(
        r#"
  symbol {head}{{}}(SortInt{{}}) : SortCmd{{}} [function{{}}()]
  axiom{{R}} \implies{{R}}(\and{{R}}({requires}, \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, X:SortInt{{}}), \top{{R}}())), \equals{{SortCmd{{}}, R}}({head}{{}}(X0:SortInt{{}}), \and{{SortCmd{{}}}}(done{{}}(), \top{{SortCmd{{}}}}()))) [priority{{}}("50"), label{{}}("{head}-done")]
  axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, X:SortInt{{}}), \top{{R}}())), \equals{{SortCmd{{}}, R}}({head}{{}}(X0:SortInt{{}}), \and{{SortCmd{{}}}}(other{{}}(), \top{{SortCmd{{}}}}()))) [priority{{}}("60"), label{{}}("{head}-other")]
"#
    )
}

/// The text of the requires-of-several-values-or and requires-predicate-at-bool equations: `ft`
/// whose `requires` encodes `#Top` (a predicate at Bool, kk:t307's `gt`), `fo` whose `requires`
/// encodes `X >Int 0 #Or X <Int -5` with no free Bool variable (kk:t125's `go`), `fp` whose
/// `requires` is the Boolean term `X >Int 0`, and `fq` whose `requires` negates the encoding of
/// `#Top`; and the rule `go(C) => fin(C)`, so that a run evaluates the application in its start.
fn requires_equation_text() -> BackendDefinition {
    let condition = |predicate: &str| {
        format!(r#"\equals{{SortBool{{}}, R}}({predicate}, \dv{{SortBool{{}}}}("true"))"#)
    };
    let mut sentences = String::from(
        r#"
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortCmd{} []
  symbol go{}(SortCmd{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol fin{}(SortCmd{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol done{}() : SortCmd{} [constructor{}(), functional{}()]
  symbol other{}() : SortCmd{} [constructor{}(), functional{}()]
  hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
  hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
  axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(go{}(C:SortCmd{}), \top{SortCmd{}}()), \and{SortCmd{}}(fin{}(C:SortCmd{}), \top{SortCmd{}}())) [label{}("go")]
"#,
    );
    let top = condition(r"\top{SortBool{}}()");
    for (head, requires) in [
        ("ft", top.clone()),
        (
            "fo",
            condition(
                r#"\or{SortBool{}}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), ltInt{}(X:SortInt{}, \dv{SortInt{}}("-5")))"#,
            ),
        ),
        (
            "fp",
            condition(r#"gtInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#),
        ),
        ("fq", format!(r"\not{{R}}({top})")),
    ] {
        sentences.push_str(&requires_equations(head, &requires));
    }
    load(&sentences)
}

/// requires-predicate-at-bool (kk:t307-req-predicate-at-bool) and requires-of-several-values-or
/// (kk:t125-req-or), both decided can-evaluate-to-true, at a function equation's `requires`: the
/// condition slot's encoding `\equals{Bool, R}(P, true)` is read as "`P` holds", `true` among the
/// values `P` denotes, where the written equality states that `P` denotes `true` alone. Where `P`
/// may denote both Booleans the two part: `ft(0)` (`P` the predicate `#Top`) and `fo(1)`, `fo(-10)`
/// (`P` a disjunction over two comparisons, one of which holds) are `done()` by the slot's
/// reading and `other()` by `evaluates-to-true`'s; `fq(0)`, whose `requires` negates the encoding,
/// is `other()` by the slot's reading and `done()` by the other. A default-mode run takes
/// `can-evaluate-to-true`, records the row on the leaf, and steps `go` to `fin` of that value; a
/// strict run stops at the start, at the row's point, taking no reading. Moved: the equation
/// applied by the slot's reading with no record and a strict run stepped too (ticket
/// krust-equation-requires-readings). Contrast: where `P` is refuted (`fo(0)`) both readings agree
/// and nothing is read, and a Boolean term (`fp(1)`, `fp(0)`) denotes one value and reads nothing.
#[test]
fn an_equations_requires_records_its_condition_slot_reading() {
    let definition = requires_equation_text();
    let at =
        |head: &str, value: i64| format!(r#"go{{}}({head}{{}}(\dv{{SortInt{{}}}}("{value}")))"#);
    let fin = |value: &str| internal_term(&definition, &format!("fin{{}}({value}{{}}())"));
    for (start, value, parameter) in [
        (at("ft", 0), "done", "requires-predicate-at-bool"),
        (at("fo", 1), "done", "requires-of-several-values-or"),
        (at("fo", -10), "done", "requires-of-several-values-or"),
        (at("fq", 0), "other", "requires-predicate-at-bool"),
    ] {
        let default = run(&definition, &start, ReadingMode::Default);
        // The end `fin(..)`, at functional{}() constructors, also records the count's pair
        // (kk:t400 and kk:t397 asked at an end, ruling a8; re-recorded).
        assert!(
            matches!(
                default.as_slice(),
                [leaf] if leaf.pattern.term == fin(value)
                    && matches!(leaf.halt_reason, HaltReason::Stuck)
                    && leaf.readings() == [ONE_VALUE, FUNCTIONAL_AXIOM, ParameterReading {
                        parameter,
                        reading: "can-evaluate-to-true",
                    }]
            ),
            "{start}: {default:#?}"
        );
        let strict = run(&definition, &start, ReadingMode::Strict);
        assert!(
            matches!(
                strict.as_slice(),
                [leaf] if leaf.readings().is_empty()
                    && match &leaf.halt_reason {
                        HaltReason::Simplification(
                            k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                        ) => points.to_string() ==parameter,
                        HaltReason::Indeterminate(reason) => names_point(reason, parameter),
                        _ => false,
                    }
            ),
            "{start}: {strict:#?}"
        );
    }
    for (start, value) in [
        (at("fo", 0), "other"),
        (at("fp", 1), "done"),
        (at("fp", 0), "other"),
    ] {
        // Nothing of the slot is read; the end asks only the count (ruling a8; re-recorded from
        // no reading in both modes).
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert!(
                steps_to_an_end_asking_only_the_count(&definition, &start, &fin(value), mode),
                "{start} {mode:?}: {:#?}",
                run(&definition, &start, mode)
            );
        }
    }
}

/// The text of the predicate simplifications whose `requires` is a condition slot: for each
/// suffix `s` of `t` (`requires` the encoding of `#Top`, a predicate at Bool), `o` (the encoding
/// of `X >Int 0 #Or X <Int -5` with no free Bool variable) and `p` (the Boolean term `X >Int 0`),
/// a function `vs` with no equation, the predicate simplification `vs(X) = 0 => #Top` under that
/// `requires`, and the rules `gs(X) => done() requires vs(X) = 0` and, at priority 60,
/// `gs(X) => other()`. `vs(X) = 0` is decided only by the simplification.
fn predicate_requires_text() -> BackendDefinition {
    let condition = |predicate: &str| {
        format!(r#"\equals{{SortBool{{}}, R}}({predicate}, \dv{{SortBool{{}}}}("true"))"#)
    };
    let mut sentences = String::from(
        r#"
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortCmd{} []
  symbol done{}() : SortCmd{} [constructor{}(), functional{}()]
  symbol other{}() : SortCmd{} [constructor{}(), functional{}()]
  hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
  hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
"#,
    );
    for (head, requires) in [
        ("t", condition(r"\top{SortBool{}}()")),
        (
            "o",
            condition(
                r#"\or{SortBool{}}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), ltInt{}(X:SortInt{}, \dv{SortInt{}}("-5")))"#,
            ),
        ),
        (
            "p",
            condition(r#"gtInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#),
        ),
    ] {
        sentences.push_str(&format!(
            r#"
  symbol g{head}{{}}(SortInt{{}}) : SortCmd{{}} [constructor{{}}(), functional{{}}()]
  symbol v{head}{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}(), no-evaluators{{}}()]
  axiom{{R}} \implies{{R}}({requires}, \equals{{R, R}}(\equals{{SortInt{{}}, R}}(v{head}{{}}(X:SortInt{{}}), \dv{{SortInt{{}}}}("0")), \and{{R}}(\top{{R}}(), \top{{R}}()))) [simplification{{}}(), label{{}}("v{head}-zero")]
  axiom{{}} \rewrites{{SortCmd{{}}}}(\and{{SortCmd{{}}}}(g{head}{{}}(X:SortInt{{}}), \equals{{SortInt{{}}, SortCmd{{}}}}(v{head}{{}}(X:SortInt{{}}), \dv{{SortInt{{}}}}("0"))), done{{}}()) [label{{}}("g{head}-done")]
  axiom{{}} \rewrites{{SortCmd{{}}}}(\and{{SortCmd{{}}}}(g{head}{{}}(X:SortInt{{}}), \top{{SortCmd{{}}}}()), other{{}}()) [priority{{}}("60"), label{{}}("g{head}-other")]
"#
        ));
    }
    load(&sentences)
}

/// requires-predicate-at-bool and requires-of-several-values-or, both decided
/// can-evaluate-to-true, at a predicate simplification's `requires`, the condition slot a term
/// equation's is: where the encoding's `P` may denote both Booleans, the simplification
/// `vt(X) = 0 => #Top` applies at `vt(0) = 0` by the slot's reading (`P` the predicate `#Top`),
/// and `vo(X) = 0 => #Top` at `vo(1) = 0` (`P` a disjunction over two comparisons, one of which
/// holds), and by `evaluates-to-true`'s reading neither does. A default-mode run takes
/// `can-evaluate-to-true`, records the row on the leaf, and steps `gt(0)` and `go(1)` to `done()`;
/// a strict run stops at the start, at the row's point, taking no reading. Moved: the
/// simplification applied by the slot's reading with no record and a strict run stepped too
/// (ticket krust-equation-requires-readings). Contrast: a Boolean term (`gp(1)`, at `vp(1) = 0`)
/// denotes one value and reads nothing.
#[test]
fn a_predicate_simplifications_requires_records_its_condition_slot_reading() {
    let definition = predicate_requires_text();
    let at = |head: &str, value: i64| format!(r#"g{head}{{}}(\dv{{SortInt{{}}}}("{value}"))"#);
    let done = internal_term(&definition, "done{}()");
    for (start, parameter) in [
        (at("t", 0), "requires-predicate-at-bool"),
        (at("o", 1), "requires-of-several-values-or"),
    ] {
        let default = run(&definition, &start, ReadingMode::Default);
        // The end `done()`, at a functional{}() constructor, also records the count's pair
        // (kk:t400 and kk:t397 asked at an end, ruling a8; re-recorded).
        assert!(
            matches!(
                default.as_slice(),
                [leaf] if leaf.pattern.term == done
                    && matches!(leaf.halt_reason, HaltReason::Stuck)
                    && leaf.readings() == [ONE_VALUE, FUNCTIONAL_AXIOM, ParameterReading {
                        parameter,
                        reading: "can-evaluate-to-true",
                    }]
            ),
            "{start}: {default:#?}"
        );
        let strict = run(&definition, &start, ReadingMode::Strict);
        assert!(
            matches!(
                strict.as_slice(),
                [leaf] if leaf.readings().is_empty()
                    && match &leaf.halt_reason {
                        HaltReason::Simplification(
                            k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                        ) => points.to_string() ==parameter,
                        HaltReason::Indeterminate(reason) => names_point(reason, parameter),
                        _ => false,
                    }
            ),
            "{start}: {strict:#?}"
        );
    }
    let start = at("p", 1);
    // Nothing of the slot is read; the end asks only the count (ruling a8; re-recorded from no
    // reading in both modes).
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert!(
            steps_to_an_end_asking_only_the_count(&definition, &start, &done, mode),
            "{start} {mode:?}: {:#?}",
            run(&definition, &start, mode)
        );
    }
}

/// The text of the claims whose `requires` is written as the condition encoding
/// `\equals{Bool, S}(P, true)`, the first argument of the left-hand side's root `\and`: with the
/// rule `start(X) => done()` and the rule `begin() => held()`, where `stay(X)` and `held()` have
/// no rule, the one-path claims
/// - `top`, `start(X) ∧ requires #Top => done()` (`P` the predicate `#Top`, kk:t307's `gt`);
/// - `or`, `start(X) ∧ requires X >Int 0 #Or X <Int -5 => done()` (`P` a disjunction over terms
///   with no free Bool variable, kk:t125's `go`);
/// - `negated`, `stay(X) ∧ requires ¬(#Top encoded) => done()`: by the slot's reading its
///   `requires` is `\not(\top)`, so the claim has no instance and holds; as written
///   `\equals(#Top, true)` holds nowhere, its negation everywhere, and `stay(X)` reaches no
///   `done()`, so the claim is false;
/// - `plain`, `start(X) ∧ requires X >Int 0 => done()` (a Boolean term, one value);
/// - `goal`, `begin() => done()`, with the circularity `bridge`, `held() ∧ requires #Top =>
///   done()`;
///
/// and the claims whose `ensures`, the last argument of the right-hand side's root `\and`, is
/// so written, each from `start(X)` with no `requires`:
/// - `ensures-top`, `=> done() ensures #Top`: by the slot's reading the destination is `done()`,
///   which `start(X)` reaches; as written `\equals(#Top, true)` holds nowhere, so the
///   destination has no instance and the claim is false;
/// - `ensures-negated`, `=> done() ensures ¬(#Top encoded)`: by the slot's reading the
///   destination has no instance, and the `done()` reached, which no rule steps, does not reach
///   it; as written it is `done()` and the claim holds;
/// - `ensures-plain`, `=> done() ensures 1 >Int 0` (a Boolean term, one value).
fn requires_claim_text() -> BackendDefinition {
    let condition = |predicate: &str| {
        format!(r#"\equals{{SortBool{{}}, SortCmd{{}}}}({predicate}, \dv{{SortBool{{}}}}("true"))"#)
    };
    let top = condition(r"\top{SortBool{}}()");
    let claim = |label: &str, requires: &str, lhs: &str| {
        format!(
            r#"
  claim{{}} \implies{{SortCmd{{}}}}(
      \and{{SortCmd{{}}}}({requires}, {lhs}),
      weakExistsFinally{{SortCmd{{}}}}(done{{}}())
  ) [label{{}}("{label}")]"#
        )
    };
    let mut sentences = String::from(
        r#"
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortCmd{} []
  symbol start{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol stay{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol begin{}() : SortCmd{} [constructor{}(), functional{}()]
  symbol held{}() : SortCmd{} [constructor{}(), functional{}()]
  symbol done{}() : SortCmd{} [constructor{}(), functional{}()]
  hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
  hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
  alias weakExistsFinally{S}(S) : S where weakExistsFinally{S}(@X:S) := @X:S []
  axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(start{}(X:SortInt{}), \top{SortCmd{}}()), \and{SortCmd{}}(done{}(), \top{SortCmd{}}())) [label{}("start")]
  axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(begin{}(), \top{SortCmd{}}()), \and{SortCmd{}}(held{}(), \top{SortCmd{}}())) [label{}("begin")]
"#,
    );
    for (label, requires, lhs) in [
        ("top", top.clone(), "start{}(X:SortInt{})"),
        (
            "or",
            condition(
                r#"\or{SortBool{}}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), ltInt{}(X:SortInt{}, \dv{SortInt{}}("-5")))"#,
            ),
            "start{}(X:SortInt{})",
        ),
        (
            "negated",
            format!(r"\not{{SortCmd{{}}}}({top})"),
            "stay{}(X:SortInt{})",
        ),
        (
            "plain",
            condition(r#"gtInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#),
            "start{}(X:SortInt{})",
        ),
        ("goal", r"\top{SortCmd{}}()".to_owned(), "begin{}()"),
        ("bridge", top.clone(), "held{}()"),
    ] {
        sentences.push_str(&claim(label, &requires, lhs));
    }
    for (label, ensures) in [
        ("ensures-top", top.clone()),
        ("ensures-negated", format!(r"\not{{SortCmd{{}}}}({top})")),
        (
            "ensures-plain",
            condition(r#"gtInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("0"))"#),
        ),
    ] {
        sentences.push_str(&format!(
            r#"
  claim{{}} \implies{{SortCmd{{}}}}(
      \and{{SortCmd{{}}}}(\top{{SortCmd{{}}}}(), start{{}}(X:SortInt{{}})),
      weakExistsFinally{{SortCmd{{}}}}(\and{{SortCmd{{}}}}(done{{}}(), {ensures}))
  ) [label{{}}("{label}")]"#
        ));
    }
    sentences.push('\n');
    load(&sentences)
}

/// The proof in `mode` of `definition`'s claim labelled `label`, with the claims labelled
/// `circularities` as its circularities.
fn prove_labelled(
    definition: &BackendDefinition,
    label: &str,
    circularities: &[&str],
    mode: ReadingMode,
) -> k_rust_backend::proof::ProofResult {
    let claim = |label: &str| {
        definition
            .reachability_claims()
            .iter()
            .find(|claim| claim.attributes.label.as_deref() == Some(label))
            .unwrap_or_else(|| panic!("the claim {label} exists"))
    };
    let circularities = circularities
        .iter()
        .map(|label| claim(label))
        .collect::<Vec<_>>();
    k_rust_backend::proof::prove_claim(
        definition,
        claim(label),
        &circularities,
        k_rust_backend::proof::ProofOptions {
            reading_mode: mode,
            ..k_rust_backend::proof::ProofOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .expect("the proof runs")
}

/// requires-predicate-at-bool and requires-of-several-values-or at a claim's `requires`
/// (`ReachabilityClaim::requires_reads`): its condition slot's encoding `\equals{Bool, S}(P,
/// true)` is read as "`P` holds", where the written equality states that `P` denotes `true`
/// alone, and the claim's instances are those its `requires` selects. A default-mode proof of
/// `top`, `or` and `negated` takes `can-evaluate-to-true` at its start and lists it: `top` and
/// `or` reach `done()` from `start(X)`, and `negated`, false as written, holds by the reading,
/// whose `requires` has no instance. A strict proof stops before its first step at the row's
/// point, taking no reading. Moved: a claim's `requires` was read so with no record, and a
/// strict proof went on (ticket krust-equation-requires-readings). A circularity whose
/// `requires` reads a row applies only in default mode, which lists the reading: `goal`,
/// `begin() => done()`, is proven through `bridge`, `held() ∧ requires #Top => done()`, there;
/// a strict proof leaves `bridge` out and its `held()` leaf, which no rule steps, is no `done()`.
/// Contrast: `plain`, a Boolean term `requires`, reads nothing and is proven in both modes.
#[test]
fn a_claims_requires_records_its_condition_slot_reading() {
    use k_rust_backend::proof::{ProofIndeterminateReason, ProofLeafOutcome, ProofStatus};
    let definition = requires_claim_text();
    let read = |parameter| {
        vec![ParameterReading {
            parameter,
            reading: "can-evaluate-to-true",
        }]
    };
    for (label, parameter) in [
        ("top", "requires-predicate-at-bool"),
        ("or", "requires-of-several-values-or"),
        ("negated", "requires-predicate-at-bool"),
    ] {
        let default = prove_labelled(&definition, label, &[], ReadingMode::Default);
        assert!(
            default.status == ProofStatus::Proven && default.readings == read(parameter),
            "{label}: {default:#?}"
        );
        let strict = prove_labelled(&definition, label, &[], ReadingMode::Strict);
        assert!(
            strict.status == ProofStatus::Indeterminate
                && strict.readings.is_empty()
                && matches!(
                    strict.leaves.as_slice(),
                    [leaf] if leaf.depth == 0 && matches!(
                        &leaf.outcome,
                        ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Simplification(
                            k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                        )) if points.to_string() ==parameter
                    )
                ),
            "{label}: {strict:#?}"
        );
    }
    let default = prove_labelled(&definition, "goal", &["bridge"], ReadingMode::Default);
    assert!(
        default.status == ProofStatus::Proven
            && default.readings == read("requires-predicate-at-bool"),
        "goal: {default:#?}"
    );
    let strict = prove_labelled(&definition, "goal", &["bridge"], ReadingMode::Strict);
    assert!(
        strict.status != ProofStatus::Proven && strict.readings.is_empty(),
        "goal: {strict:#?}"
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let plain = prove_labelled(&definition, "plain", &[], mode);
        assert!(
            plain.status == ProofStatus::Proven && plain.readings.is_empty(),
            "plain {mode:?}: {plain:#?}"
        );
        let goal = prove_labelled(&definition, "goal", &[], mode);
        assert!(
            goal.status != ProofStatus::Proven && goal.readings.is_empty(),
            "goal {mode:?}: {goal:#?}"
        );
    }
}

/// requires-predicate-at-bool at a claim's `ensures` (`ReachabilityClaim::ensures_reads`): the
/// destination's condition slot is read as the `requires`' is, and an answer rests on the row
/// where it rests on the destination (`proof::answer_destination_reads`). `ensures-top`'s
/// `done()` leaf reaches the destination only by the slot's reading: a default-mode proof is
/// `Proven` and lists `can-evaluate-to-true`, a strict one leaves that leaf open at the row,
/// `Indeterminate`. `ensures-negated`'s `done()` leaf, which no rule steps, fails to reach the
/// destination only by the reading, the encoding standing under a negation: a default-mode
/// proof is not proven and lists the reading, a strict one leaves the leaf open at the row.
/// Moved: a claim's `ensures` was read so with no record (ticket
/// krust-equation-requires-readings). Contrast: `ensures-plain`, a Boolean term, reads nothing
/// and is proven in both modes.
#[test]
fn a_claims_ensures_records_its_condition_slot_reading() {
    use k_rust_backend::proof::{ProofIndeterminateReason, ProofLeafOutcome, ProofStatus};
    let definition = requires_claim_text();
    let read = vec![ParameterReading {
        parameter: "requires-predicate-at-bool",
        reading: "can-evaluate-to-true",
    }];
    let open_at_row = |result: &k_rust_backend::proof::ProofResult| {
        result.status == ProofStatus::Indeterminate
            && result.readings.is_empty()
            && result.leaves.iter().any(|leaf| {
                matches!(
                    &leaf.outcome,
                    ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Simplification(
                        k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                    )) if points.to_string() =="requires-predicate-at-bool"
                )
            })
    };
    let default = prove_labelled(&definition, "ensures-top", &[], ReadingMode::Default);
    assert!(
        default.status == ProofStatus::Proven && default.readings == read,
        "ensures-top: {default:#?}"
    );
    let default = prove_labelled(&definition, "ensures-negated", &[], ReadingMode::Default);
    assert!(
        default.status != ProofStatus::Proven && default.readings == read,
        "ensures-negated: {default:#?}"
    );
    for label in ["ensures-top", "ensures-negated"] {
        let strict = prove_labelled(&definition, label, &[], ReadingMode::Strict);
        assert!(open_at_row(&strict), "{label}: {strict:#?}");
    }
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let plain = prove_labelled(&definition, "ensures-plain", &[], mode);
        assert!(
            plain.status == ProofStatus::Proven && plain.readings.is_empty(),
            "ensures-plain {mode:?}: {plain:#?}"
        );
    }
}

/// A leaf of a run: its term, its readings as `(parameter, reading)`, and the registry row it
/// halted at, before a step or in the simplification of its state.
type ReadLeaf = (
    k_rust_backend::term::Term,
    Vec<(String, String)>,
    Option<String>,
);

/// Each leaf of a run ([`ReadLeaf`]).
fn read_leaves(definition: &BackendDefinition, initial: &str, mode: ReadingMode) -> Vec<ReadLeaf> {
    read_leaves_under(definition, initial, mode, NamedReadings::default())
}

/// [`read_leaves`] under the named readings `named`.
fn read_leaves_under(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
    named: NamedReadings,
) -> Vec<ReadLeaf> {
    run_from_start_under(definition, initial, mode, &[], named)
        .into_iter()
        .map(|leaf| {
            let readings = leaf
                .readings()
                .iter()
                .map(|reading| (reading.parameter.to_string(), reading.reading.to_string()))
                .collect();
            let halted = match &leaf.halt_reason {
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. })
                | HaltReason::Simplification(
                    k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                ) => Some(points.to_string()),
                _ => None,
            };
            (leaf.pattern.term, readings, halted)
        })
        .collect()
}

/// A `SET.Set` sort of `KItem`s with `SET.in` (`inSet`) and `SET.union` (`unionSet`), the
/// constructor `c`, declared without `functional{}()`, and with its one-value sentence (form F1)
/// where `stated`, and the rules `inS(K, S) => done(inSet(K, S))` and `unS(L, R) =>
/// doneS(unionSet(L, R))`.
fn identity_hook_text(stated: bool) -> BackendDefinition {
    let f1 = if stated {
        r#"axiom{R} \exists{R}(Val:SortP{}, \equals{SortP{}, R}(Val:SortP{}, c{}())) []"#
    } else {
        ""
    };
    load(&format!(
        r#"
  sort SortKItem{{}} []
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort SortP{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  axiom{{R}} \exists{{R}}(Value:SortKItem{{}},
      \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortP{{}}, SortKItem{{}}}}(From:SortP{{}})))
      [subsort{{SortP{{}}, SortKItem{{}}}}()]
  symbol c{{}}() : SortP{{}} [constructor{{}}()]
  symbol d{{}}() : SortP{{}} [constructor{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortP{{}}, \equals{{SortP{{}}, R}}(Val:SortP{{}}, d{{}}())) []
  {f1}
  hooked-sort SortSet{{}}
    [hook{{}}("SET.Set"), unit{{}}(Lbl'Stop'Set{{}}()), element{{}}(LblSetItem{{}}()),
     concat{{}}(Lbl'Unds'Set'Unds'{{}}())]
  hooked-symbol Lbl'Stop'Set{{}}() : SortSet{{}} [function{{}}(), total{{}}(), hook{{}}("SET.unit")]
  hooked-symbol LblSetItem{{}}(SortKItem{{}}) : SortSet{{}}
    [function{{}}(), total{{}}(), hook{{}}("SET.element")]
  hooked-symbol Lbl'Unds'Set'Unds'{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}}
    [function{{}}(), hook{{}}("SET.concat"), assoc{{}}(), comm{{}}(), idem{{}}()]
  hooked-symbol inSet{{}}(SortKItem{{}}, SortSet{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("SET.in")]
  hooked-symbol unionSet{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}}
    [function{{}}(), total{{}}(), hook{{}}("SET.union")]
  sort SortC{{}} []
  symbol done{{}}(SortBool{{}}) : SortC{{}} [constructor{{}}()]
  symbol doneS{{}}(SortSet{{}}) : SortC{{}} [constructor{{}}()]
  symbol inS{{}}(SortKItem{{}}, SortSet{{}}) : SortC{{}} [constructor{{}}()]
  symbol unS{{}}(SortSet{{}}, SortSet{{}}) : SortC{{}} [constructor{{}}()]
  axiom{{}} \rewrites{{SortC{{}}}}(
      \and{{SortC{{}}}}(inS{{}}(K:SortKItem{{}}, S:SortSet{{}}), \top{{SortC{{}}}}()),
      done{{}}(inSet{{}}(K:SortKItem{{}}, S:SortSet{{}}))) [label{{}}("in")]
  axiom{{}} \rewrites{{SortC{{}}}}(
      \and{{SortC{{}}}}(unS{{}}(L:SortSet{{}}, R:SortSet{{}}), \top{{SortC{{}}}}()),
      doneS{{}}(unionSet{{}}(L:SortSet{{}}, R:SortSet{{}}))) [label{{}}("union")]
"#
    ))
}

/// constructor-term-value-count (kk:t400-ctor-functional, decided `one-value`) at the collection
/// hooks that decide by term identity: `c() in SetItem(c())` is `true`, and `SetItem(c()) |Set
/// SetItem(c())` keeps `c()` once, only where `c()` denotes at most one element (under
/// `at-least-one` the operand may be one element of `c()` and the set hold another, giving
/// `false` and a set of two). Whether or not `c`'s one-value sentence (form F1) is written, `c`
/// is a constructor kk:t400's reader's test selects, and the written sentence states its
/// at-least part alone under `at-least-one` (ruling a8 (ii)): in both texts a default-mode run
/// takes `one-value` and records it, a strict run stops at the point, and a strict run naming
/// `one-value` reaches the identity answer and lists it. At hook level, with F1 written, a
/// default scope records `one-value`, a strict one stops, and no scope leaves the application.
/// `c() in SetItem(d())` is `false` by a difference of values in both texts, reading nothing at
/// the hook: a strict run gets past it to the end `done(false)`, where the end asks the count.
/// The rewrite step itself asks no count (ruling a8, which sites ask t400): what is recorded is
/// the hook's. Moved: these hooks gave the identity answer with no record and a strict run went
/// on (ticket krust-ctor-value-count-load-reading); with the sentence written they did so until
/// ruling a8 (ii).
#[test]
fn the_collection_hooks_deciding_by_term_identity_read_a_constructors_one_value() {
    const ONE_VALUE: (&str, &str) = ("constructor-term-value-count", "one-value");
    let one_value_named =
        || NamedReadings::from_ids(&[ONE_VALUE_ID]).expect("the reading is named");
    let c = "inj{SortP{}, SortKItem{}}(c{}())";
    let d = "inj{SortP{}, SortKItem{}}(d{}())";
    let item = |element: &str| format!("LblSetItem{{}}({element})");
    let starts = [
        (
            format!("inS{{}}({c}, {})", item(c)),
            r#"done{}(\dv{SortBool{}}("true"))"#.to_owned(),
        ),
        (
            format!("unS{{}}({}, {})", item(c), item(c)),
            format!("doneS{{}}({})", item(c)),
        ),
    ];
    let unstated = identity_hook_text(false);
    let stated = identity_hook_text(true);
    let one_value = (ONE_VALUE.0.to_owned(), ONE_VALUE.1.to_owned());
    for definition in [&unstated, &stated] {
        for (start, end) in &starts {
            let default = read_leaves(definition, start, ReadingMode::Default);
            assert!(
                matches!(default.as_slice(), [(term, readings, None)]
                    if *term == internal_term(definition, end) && readings.contains(&one_value)),
                "{start}: {default:#?}"
            );
            let strict = read_leaves(definition, start, ReadingMode::Strict);
            assert!(
                matches!(strict.as_slice(), [(term, readings, Some(point))]
                    if *term != internal_term(definition, end)
                        && readings.is_empty()
                        && point == "constructor-term-value-count"),
                "{start}: {strict:#?}"
            );
            let named =
                read_leaves_under(definition, start, ReadingMode::Strict, one_value_named());
            assert!(
                matches!(named.as_slice(), [(term, readings, None)]
                    if *term == internal_term(definition, end) && readings.contains(&one_value)),
                "{start} named: {named:#?}"
            );
        }
    }
    // The hooks themselves, with `c`'s one-value sentence written: each answers in a default
    // scope, recording `one-value`, stops in a strict one, and is left unevaluated outside
    // every scope.
    for (hook, arguments) in [
        ("SET.in", [c.to_owned(), item(c)]),
        ("SET.union", [item(c), item(c)]),
    ] {
        let arguments: Vec<_> = arguments
            .iter()
            .map(|argument| internal_term(&stated, argument))
            .collect();
        let valued = |result: &_| {
            matches!(
                result,
                Ok(Ok(k_rust_backend::builtin::BuiltinResult::Value(_)))
            )
        };
        let default = ReadingScope::enter(ReadingMode::Default);
        let result = k_rust_backend::builtin::evaluate_hook(hook, &arguments);
        assert!(valued(&result), "{hook} default: {result:?}");
        assert!(
            default
                .readings()
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .eq([ONE_VALUE]),
            "{hook} default"
        );
        drop(default);
        let strict = ReadingScope::enter(ReadingMode::Strict);
        let result = k_rust_backend::builtin::evaluate_hook(hook, &arguments);
        assert!(!valued(&result), "{hook} strict: {result:?}");
        assert_eq!(
            strict.opened(),
            Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into()),
            "{hook} strict"
        );
        drop(strict);
        let result = k_rust_backend::builtin::evaluate_hook(hook, &arguments);
        assert!(!valued(&result), "{hook} no scope: {result:?}");
    }
    // Contrast: `c() in SetItem(d())` reads no count at the hook. Its end `done(false)`, a
    // constructor term, asks the count (ruling a8, asked at an end; re-recorded from no reading
    // in both modes), so the contrast is where strict stops: past the hook, at the end, where
    // the identity answers above stop before it; default records `one-value` from the end alone.
    let absent = format!("inS{{}}({c}, {})", item(d));
    let falsity = r#"done{}(\dv{SortBool{}}("false"))"#;
    for definition in [&unstated, &stated] {
        let default = read_leaves(definition, &absent, ReadingMode::Default);
        assert!(
            matches!(default.as_slice(), [(term, readings, None)]
                if *term == internal_term(definition, falsity)
                    && *readings == [one_value.clone()]),
            "Default: {default:#?}"
        );
        let strict = read_leaves(definition, &absent, ReadingMode::Strict);
        assert!(
            matches!(strict.as_slice(), [(term, readings, Some(point))]
                if *term == internal_term(definition, falsity)
                    && readings.is_empty()
                    && point == "constructor-term-value-count"),
            "Strict: {strict:#?}"
        );
    }
}

/// `K` with `kseq` and `dotk`, `KEQUAL.eq` (`eqK`) and `KEQUAL.ne` (`neK`) on it with `=/=K`'s
/// equation `neK(K1, K2) = notBool(eqK(K1, K2))`, and the user sort `P` below `KItem` with three
/// constructors kk:t400-ctor-functional's reader's test selects: `c`, `e` declared
/// `functional{}()`, and `d`, whose one-value sentence (form F1) is written. Where `stated`, the
/// F1 sentences of `c` and `e` are written too.
fn kequal_text(stated: bool) -> BackendDefinition {
    let f1 = |symbol: &str| {
        format!(
            r#"axiom{{R}} \exists{{R}}(Val:SortP{{}}, \equals{{SortP{{}}, R}}(Val:SortP{{}}, {symbol}{{}}())) []"#
        )
    };
    let stated_f1 = if stated {
        format!("{}\n  {}", f1("c"), f1("e"))
    } else {
        String::new()
    };
    let d_f1 = f1("d");
    load(&format!(
        r#"
  sort SortKItem{{}} []
  sort SortK{{}} []
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort SortP{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  axiom{{R}} \exists{{R}}(Value:SortKItem{{}},
      \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortP{{}}, SortKItem{{}}}}(From:SortP{{}})))
      [subsort{{SortP{{}}, SortKItem{{}}}}()]
  symbol kseq{{}}(SortKItem{{}}, SortK{{}}) : SortK{{}} [constructor{{}}(), functional{{}}()]
  symbol dotk{{}}() : SortK{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : SortP{{}} [constructor{{}}()]
  symbol d{{}}() : SortP{{}} [constructor{{}}()]
  symbol e{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  {d_f1}
  {stated_f1}
  hooked-symbol notBool{{}}(SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.not")]
  hooked-symbol eqK{{}}(SortK{{}}, SortK{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("KEQUAL.eq")]
  hooked-symbol neK{{}}(SortK{{}}, SortK{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("KEQUAL.ne")]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(),
        \and{{R}}(\in{{SortK{{}}, R}}(X0:SortK{{}}, K1:SortK{{}}),
          \and{{R}}(\in{{SortK{{}}, R}}(X1:SortK{{}}, K2:SortK{{}}), \top{{R}}()))),
      \equals{{SortBool{{}}, R}}(neK{{}}(X0:SortK{{}}, X1:SortK{{}}),
        \and{{SortBool{{}}}}(notBool{{}}(eqK{{}}(K1:SortK{{}}, K2:SortK{{}})), \top{{SortBool{{}}}}()))
  ) [label{{}}("ne-equation")]
"#
    ))
}

/// What `fresh(1) ==K fresh(1)` and `fresh(1) =/=K fresh(1)` mean at a constructor
/// kk:t400-ctor-functional's reader's test selects, F1 written or not (ruling a8 (ii); a8
/// 2026-12-02 KEQUAL). `==K` applies pointwise, and under `at-least-one` the operand may denote
/// several elements, so `true` (and `=/=K`'s `false`) rests on the operand's at most one value:
/// a default-mode scope takes the reading that gives it and records it, a strict scope stops at
/// its point, and work in no scope leaves both applications unevaluated. `=/=K` agrees with its
/// equation `notBool (K1 ==K K2)` in every scope: it withholds exactly where `==K` does and is
/// its negation where `==K` decides. Checked at the hooks themselves, through the simplifier
/// (`neK` applied, against the equation's right side), and as predicates (`eqK(..) = true`,
/// `neK(..) = false`). The readings are those that give the constructor's at most one value: t400's
/// `one-value` alone at `c`, which carries no `functional{}()`; at `e`, written `functional{}()`,
/// the pair t400's `one-value` and kk:t397's `functional-axiom`, either of which gives the
/// count, F1 written or not (T400-END's pair): a default-mode scope records both, a strict
/// scope stops at both points jointly. The cause is the
/// pair's identity: `c` against `d` differs in every reading, so it is decided in every scope
/// and reads nothing.
#[test]
fn kequal_and_its_negation_agree_at_a_selected_constructor_in_every_scope() {
    use k_rust_backend::builtin::{BuiltinResult, evaluate_hook};
    use k_rust_backend::open_point::{RequestAnswer, read_request};
    use k_rust_backend::rule::Predicate;
    use k_rust_backend::simplify::SimplificationOptions;
    use k_rust_backend::term::Term;
    use std::collections::BTreeSet;

    let k = |constructor: &str| {
        format!("kseq{{}}(inj{{SortP{{}}, SortKItem{{}}}}({constructor}{{}}()), dotk{{}}())")
    };
    let truth = |value: bool| format!(r#"\dv{{SortBool{{}}}}("{value}")"#);
    // The value of a hook in the scope it is evaluated in: `Some(b)` where it gives the Boolean
    // `b`, `None` where it leaves the application.
    let hook_value =
        |definition: &BackendDefinition, hook: &str, arguments: &[Term]| match evaluate_hook(
            hook, arguments,
        ) {
            Ok(Ok(BuiltinResult::Value(value))) => {
                Some(value == internal_term(definition, &truth(true)))
            }
            Ok(Ok(BuiltinResult::NotApplicable)) => None,
            other => panic!("{hook}: {other:?}"),
        };
    // A simplification's term, `None` where it stopped (at an open point, in a strict request).
    let simplified = |definition: &BackendDefinition, term: &Term| {
        crate::support::unstopped::simplify(definition, term, SimplificationOptions::default())
            .ok()
            .map(|simplification| simplification.term)
    };
    let predicate = |definition: &BackendDefinition, source: &str| {
        let syntax = k_rust_kore::kore::parser::parse_pattern(source).expect("parses");
        definition
            .admit_unverified(&syntax, &[])
            .internalize_predicate()
            .expect("internalizes")
            .0
    };
    let simplified_predicate = |definition: &BackendDefinition, predicate: &Predicate| {
        crate::support::unstopped::simplify_predicate_with_solver(
            definition,
            predicate,
            &[],
            SimplificationOptions::default(),
            &k_rust_backend::smt::NoSolver,
        )
        .ok()
    };
    for stated in [false, true] {
        let definition = kequal_text(stated);
        for (left, right, expected) in [
            ("c", "c", None),
            ("e", "e", None),
            ("c", "d", Some(false)),
            ("d", "c", Some(false)),
        ] {
            let case = format!("{left} against {right}, F1 written: {stated}");
            // The readings `true` rests on, where the pair is one term, sorted: none where the
            // answer holds in every reading. `e`'s at most one value is given by either of the
            // pair, so its use asks both, F1 written or not.
            let mut readings: Vec<ParameterReading> = match (expected, left) {
                (Some(_), _) => vec![],
                (None, "e") => vec![ONE_VALUE, FUNCTIONAL_AXIOM],
                (None, _) => vec![ONE_VALUE],
            };
            readings.sort();
            // The points a strict scope stops at: the parameters of those readings, as a set.
            let points: Option<BTreeSet<&str>> = (!readings.is_empty())
                .then(|| readings.iter().map(|reading| reading.parameter).collect());
            let point_names = |points: OpenPoints| -> BTreeSet<&str> {
                points.iter().map(OpenPoint::parameter_name).collect()
            };
            let arguments = [
                internal_term(&definition, &k(left)),
                internal_term(&definition, &k(right)),
            ];
            let eq = internal_term(&definition, &format!("eqK{{}}({}, {})", k(left), k(right)));
            let ne = internal_term(&definition, &format!("neK{{}}({}, {})", k(left), k(right)));
            let by_equation = internal_term(
                &definition,
                &format!("notBool{{}}(eqK{{}}({}, {}))", k(left), k(right)),
            );
            let eq_true = predicate(
                &definition,
                &format!(
                    r#"\equals{{SortBool{{}}, SortP{{}}}}(eqK{{}}({}, {}), {})"#,
                    k(left),
                    k(right),
                    truth(true)
                ),
            );
            let ne_false = predicate(
                &definition,
                &format!(
                    r#"\equals{{SortBool{{}}, SortP{{}}}}(neK{{}}({}, {}), {})"#,
                    k(left),
                    k(right),
                    truth(false)
                ),
            );

            // The hooks in a default-mode scope: both decide, as negations, recording the
            // reading `true` rests on.
            let scope = ReadingScope::enter(ReadingMode::Default);
            let equal = hook_value(&definition, "KEQUAL.eq", &arguments);
            let differ = hook_value(&definition, "KEQUAL.ne", &arguments);
            assert_eq!(equal, Some(expected.unwrap_or(true)), "{case}: eq default");
            assert_eq!(differ, equal.map(|equal| !equal), "{case}: ne default");
            assert_eq!(scope.readings(), readings, "{case}: hooks default");
            assert_eq!(scope.opened(), None, "{case}: hooks default");
            drop(scope);
            // In a strict scope: both stop at the reading's point where `true` rests on it.
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let equal = hook_value(&definition, "KEQUAL.eq", &arguments);
            let differ = hook_value(&definition, "KEQUAL.ne", &arguments);
            assert_eq!(equal, expected, "{case}: eq strict");
            assert_eq!(differ, expected.map(|equal| !equal), "{case}: ne strict");
            assert_eq!(
                scope.opened().map(point_names),
                points,
                "{case}: hooks strict"
            );
            assert!(scope.readings().is_empty(), "{case}: hooks strict");
            drop(scope);
            // In no scope: both leave the application where `true` rests on the reading.
            assert_eq!(
                hook_value(&definition, "KEQUAL.eq", &arguments),
                expected,
                "{case}: eq no scope"
            );
            assert_eq!(
                hook_value(&definition, "KEQUAL.ne", &arguments),
                expected.map(|equal| !equal),
                "{case}: ne no scope"
            );

            // Through the simplifier, as a request in each mode: `neK` and its equation's right
            // side give one answer, `eqK` its negation.
            let value = |term: &str| internal_term(&definition, term);
            let request = |mode, term: &Term| {
                read_request(mode, &definition, &[], || simplified(&definition, term))
            };
            for (term, value_of) in [
                (&eq, expected.unwrap_or(true)),
                (&ne, !expected.unwrap_or(true)),
                (&by_equation, !expected.unwrap_or(true)),
            ] {
                match request(ReadingMode::Default, term) {
                    RequestAnswer::Answered {
                        value: simplified,
                        readings: taken,
                    } => {
                        assert_eq!(
                            simplified,
                            Some(value(&truth(value_of))),
                            "{case}: {term:?}"
                        );
                        assert_eq!(taken, readings, "{case}: {term:?} default");
                    }
                    open => panic!("{case}: {term:?} default: {open:?}"),
                }
                match (request(ReadingMode::Strict, term), &points) {
                    (RequestAnswer::Open(opened), Some(points)) => {
                        assert_eq!(point_names(opened), *points, "{case}: {term:?}");
                    }
                    (
                        RequestAnswer::Answered {
                            value: simplified,
                            readings: taken,
                        },
                        None,
                    ) => {
                        assert_eq!(
                            simplified,
                            Some(value(&truth(value_of))),
                            "{case}: {term:?}"
                        );
                        assert!(taken.is_empty(), "{case}: {term:?} strict");
                    }
                    other => panic!("{case}: {term:?} strict: {other:?}"),
                }
            }
            let ne_simplified = simplified(&definition, &ne).expect("no scope stops nowhere");
            assert_eq!(
                Some(ne_simplified.clone()),
                simplified(&definition, &by_equation),
                "{case}: =/=K and its equation, no scope"
            );
            let decided =
                |term: &Term| *term == value(&truth(true)) || *term == value(&truth(false));
            assert_eq!(
                !decided(&ne_simplified),
                expected.is_none(),
                "{case}: no scope: {ne_simplified:?}"
            );

            // As predicates: `eqK(..) = true` and `neK(..) = false` hold where the operands are
            // one value, read as the hooks read it.
            for stated_predicate in [&eq_true, &ne_false] {
                let holds = expected.is_none();
                let expected_predicate = if holds {
                    Predicate::True
                } else {
                    Predicate::False
                };
                match read_request(ReadingMode::Default, &definition, &[], || {
                    simplified_predicate(&definition, stated_predicate)
                }) {
                    RequestAnswer::Answered {
                        value: simplified,
                        readings: taken,
                    } => {
                        assert_eq!(
                            simplified,
                            Some(expected_predicate.clone()),
                            "{case}: {stated_predicate:?}"
                        );
                        assert_eq!(taken, readings, "{case}: {stated_predicate:?} default");
                    }
                    open => panic!("{case}: {stated_predicate:?} default: {open:?}"),
                }
                let strict = read_request(ReadingMode::Strict, &definition, &[], || {
                    simplified_predicate(&definition, stated_predicate)
                });
                match (strict, &points) {
                    (RequestAnswer::Open(opened), Some(points)) => {
                        assert_eq!(point_names(opened), *points, "{case}");
                    }
                    (
                        RequestAnswer::Answered {
                            value: simplified, ..
                        },
                        None,
                    ) => {
                        assert_eq!(
                            simplified,
                            Some(expected_predicate.clone()),
                            "{case}: {stated_predicate:?}"
                        );
                    }
                    other => panic!("{case}: {stated_predicate:?} strict: {other:?}"),
                }
                let unscoped = simplified_predicate(&definition, stated_predicate)
                    .expect("no scope stops nowhere");
                assert_eq!(
                    matches!(unscoped, Predicate::True | Predicate::False),
                    !holds,
                    "{case}: {stated_predicate:?} no scope: {unscoped:?}"
                );
            }
        }
        // A variable denotes one element: `X ==K c = true` is the equation `X = c` in every
        // scope, reading nothing, while `X ==K c = false` (`X` not among `c`'s elements) is the
        // disequation only where `c` denotes one element too, which no scope leaves as it is
        // and a default-mode scope reads.
        let x = Term::variable(k_rust_backend::term::Variable::new(
            "X",
            k_rust_backend::term::Sort::simple("SortP"),
        ));
        let c = internal_term(&definition, "c{}()");
        let equation = Predicate::Equals(x.clone(), c.clone());
        let comparison = |value: bool| {
            predicate(
                &definition,
                &format!(
                    r#"\equals{{SortBool{{}}, SortP{{}}}}(eqK{{}}({}, {}), {})"#,
                    "kseq{}(inj{SortP{}, SortKItem{}}(X:SortP{}), dotk{}())",
                    k("c"),
                    truth(value)
                ),
            )
        };
        let is_equation = |predicate: &Predicate| match predicate {
            Predicate::Equals(left, right) => {
                (*left == x && *right == c) || (*left == c && *right == x)
            }
            _ => false,
        };
        let is_disequation = |predicate: &Predicate| matches!(predicate, Predicate::Not(inner) if is_equation(inner));
        let unscoped =
            simplified_predicate(&definition, &comparison(true)).expect("no scope stops nowhere");
        assert!(
            is_equation(&unscoped),
            "{stated}: {unscoped:?} {equation:?}"
        );
        let unscoped =
            simplified_predicate(&definition, &comparison(false)).expect("no scope stops nowhere");
        assert!(!is_disequation(&unscoped), "{stated}: {unscoped:?}");
        match read_request(ReadingMode::Default, &definition, &[], || {
            simplified_predicate(&definition, &comparison(false))
        }) {
            RequestAnswer::Answered {
                value: Some(simplified),
                readings,
            } => {
                assert!(is_disequation(&simplified), "{stated}: {simplified:?}");
                assert_eq!(readings, [ONE_VALUE], "{stated}");
            }
            other => panic!("{stated}: {other:?}"),
        }
    }
}

/// The reading id of kk:t400-ctor-functional's `one-value`.
const ONE_VALUE_ID: &str = "kk:t400-ctor-functional#one-value";

/// kk:t400-ctor-functional's `one-value`.
const ONE_VALUE: ParameterReading = ParameterReading {
    parameter: "constructor-term-value-count",
    reading: "one-value",
};

/// A `SET.Set` sort of `KItem`s with `SET.in` (`inSet`), the constructor `c` declared
/// `functional{}()`, with its one-value sentence (form F1) where `stated`, and the rule
/// `e() => c()`.
fn functional_constructor_text(stated: bool) -> BackendDefinition {
    let f1 = if stated {
        r#"axiom{R} \exists{R}(Val:SortP{}, \equals{SortP{}, R}(Val:SortP{}, c{}())) []"#
    } else {
        ""
    };
    load(&format!(
        r#"
  sort SortKItem{{}} []
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort SortP{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  axiom{{R}} \exists{{R}}(Value:SortKItem{{}},
      \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortP{{}}, SortKItem{{}}}}(From:SortP{{}})))
      [subsort{{SortP{{}}, SortKItem{{}}}}()]
  symbol c{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol e{{}}() : SortP{{}} [constructor{{}}()]
  {f1}
  hooked-sort SortSet{{}}
    [hook{{}}("SET.Set"), unit{{}}(Lbl'Stop'Set{{}}()), element{{}}(LblSetItem{{}}()),
     concat{{}}(Lbl'Unds'Set'Unds'{{}}())]
  hooked-symbol Lbl'Stop'Set{{}}() : SortSet{{}} [function{{}}(), total{{}}(), hook{{}}("SET.unit")]
  hooked-symbol LblSetItem{{}}(SortKItem{{}}) : SortSet{{}}
    [function{{}}(), total{{}}(), hook{{}}("SET.element")]
  hooked-symbol Lbl'Unds'Set'Unds'{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}}
    [function{{}}(), hook{{}}("SET.concat"), assoc{{}}(), comm{{}}(), idem{{}}()]
  hooked-symbol inSet{{}}(SortKItem{{}}, SortSet{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("SET.in")]
  axiom{{}} \rewrites{{SortP{{}}}}(
      \and{{SortP{{}}}}(e{{}}(), \top{{SortP{{}}}}()), c{{}}()) [label{{}}("make")]
"#
    ))
}

/// Which entry governs a constructor's count (ruling a8, ruling 1) is one choice at a collection
/// hook that reads two occurrences of it as one element. `c` is a constructor kk:t400's reader's
/// test selects, declared `functional{}()`, its one-value sentence (F1) written or not.
///
/// In both texts `c` is written `functional{}()`, so its at-most part rests on the pair {kk:t400
/// `one-value`, kk:t397 `functional-axiom`}, either sufficing (ruling a8, 2026-12-02: the pair
/// comes from the symbol, at every site; f67851f3d2: a written F1 at a selected constructor
/// states only its at-least part, so it changes nothing here): `SET.in` records both in
/// default, a strict scope stops open at both points jointly, and a strict scope naming
/// `one-value` alone answers. The one choice is the pair's: either reading named gives the
/// answer. Re-recorded from one reading in default and, without F1, a stop under named
/// `one-value`; then from a strict stop at the one point chosen by whether F1 is written
/// (`constructor-term-value-count` with it, `functional-attribute-meaning` without) to the pair
/// (STOPSET: a stop names its whole set).
///
/// Contrast, same texts: the step `e() => c()` writes one occurrence of `c` and decides nothing
/// by identity between occurrences or by a count, so it asks no count (ruling a8, which sites
/// ask t400): it reaches `c()` in both modes. There, at the end, the count is asked (re-recorded,
/// ruling a8): default records the pair, and a strict run stops at `c()`, past the step, open at
/// both points of the pair (STOPSET), where at the hook it stops before the hook answers.
#[test]
fn a_constructors_count_reading_is_one_choice_at_a_hook_and_unread_at_the_step() {
    let c = "inj{SortP{}, SortKItem{}}(c{}())";
    let one_value_named =
        || NamedReadings::from_ids(&[ONE_VALUE_ID]).expect("the reading is named");
    for stated in [true, false] {
        let definition = functional_constructor_text(stated);
        let pair_points = OpenPoints::of([
            OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
            OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
        ]);
        // The step. It asks no count; its end `c()` does (ruling a8, asked at an end;
        // re-recorded from no reading in both modes): default records the count's pair there,
        // and a strict run gets past the step and stops at `c()`, open at both points of the
        // pair, F1 written or not (re-recorded from the one chosen point, STOPSET).
        let end = internal_term(&definition, "c{}()");
        let pair = [ONE_VALUE, FUNCTIONAL_AXIOM]
            .map(|reading| (reading.parameter.to_owned(), reading.reading.to_owned()));
        let leaves = read_leaves(&definition, "e{}()", ReadingMode::Default);
        assert!(
            matches!(leaves.as_slice(), [(term, readings, None)]
                if *term == end && *readings == pair),
            "stated {stated}, step Default: {leaves:#?}"
        );
        let leaves = read_leaves(&definition, "e{}()", ReadingMode::Strict);
        assert!(
            matches!(leaves.as_slice(), [(term, readings, Some(stop))]
                if *term == end && readings.is_empty() && stop == COUNT_PAIR_POINTS),
            "stated {stated}, step Strict: {leaves:#?}"
        );
        // The hook.
        let arguments = [
            internal_term(&definition, c),
            internal_term(&definition, &format!("LblSetItem{{}}({c})")),
        ];
        let valued = |result: &_| {
            matches!(
                result,
                Ok(Ok(k_rust_backend::builtin::BuiltinResult::Value(_)))
            )
        };
        let default = ReadingScope::enter(ReadingMode::Default);
        let result = k_rust_backend::builtin::evaluate_hook("SET.in", &arguments);
        assert!(valued(&result), "stated {stated}, hook default: {result:?}");
        assert_eq!(
            default.readings(),
            [ONE_VALUE, FUNCTIONAL_AXIOM],
            "stated {stated}, hook default"
        );
        drop(default);
        let strict = ReadingScope::enter(ReadingMode::Strict);
        let result = k_rust_backend::builtin::evaluate_hook("SET.in", &arguments);
        assert!(!valued(&result), "stated {stated}, hook strict: {result:?}");
        assert_eq!(strict.opened(), pair_points, "stated {stated}, hook strict");
        drop(strict);
        let named = ReadingScope::enter_named(ReadingMode::Strict, one_value_named());
        let result = k_rust_backend::builtin::evaluate_hook("SET.in", &arguments);
        assert!(
            valued(&result),
            "stated {stated}, hook naming one-value: {result:?}"
        );
        assert_eq!(
            named.opened(),
            None,
            "stated {stated}, hook naming one-value"
        );
        drop(named);
    }
}

/// float-zero-literal-sign (kk:t290-float-literal-neg-zero, decided `written-sign`) at
/// `SET.difference`: `SetItem(0.0) -Set SetItem(-0.0)` keeps `0.0` only where the two zero tokens
/// name two zeros, which `written-sign` gives (under the other reading `0.0` may be the right
/// operand's element, removed). A default-mode run takes `written-sign`, records it, and gives
/// `SetItem(0.0)`; a strict run stops at the point. Where no zero pair separates a kept element
/// from the right operand's (`SetItem(0.0) SetItem(1.0) -Set SetItem(1.0)`, `SetItem(0.0) -Set
/// SetItem(1.0)`), or the element is removed as the same term (`SetItem(0.0) -Set SetItem(0.0)`),
/// neither mode reads the row. Moved: the hook kept `0.0` by its text with no record and a strict
/// run went on (ticket krust-float-zero-literal-sign).
#[test]
fn set_difference_of_the_two_zeros_reads_written_sign() {
    const WRITTEN_SIGN: (&str, &str) = ("float-zero-literal-sign", "written-sign");
    let definition = load(
        r#"
  sort SortKItem{} []
  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortFloat{}, SortKItem{}}(From:SortFloat{})))
      [subsort{SortFloat{}, SortKItem{}}()]
  hooked-sort SortSet{}
    [hook{}("SET.Set"), unit{}(Lbl'Stop'Set{}()), element{}(LblSetItem{}()),
     concat{}(Lbl'Unds'Set'Unds'{}())]
  hooked-symbol Lbl'Stop'Set{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol LblSetItem{}(SortKItem{}) : SortSet{}
    [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  hooked-symbol diffSet{}(SortSet{}, SortSet{}) : SortSet{}
    [function{}(), total{}(), hook{}("SET.difference")]
  sort SortC{} []
  symbol doneS{}(SortSet{}) : SortC{} [constructor{}()]
  symbol diffS{}(SortSet{}, SortSet{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(diffS{}(L:SortSet{}, R:SortSet{}), \top{SortC{}}()),
      doneS{}(diffSet{}(L:SortSet{}, R:SortSet{}))) [label{}("diff")]
"#,
    );
    let float = |text: &str| {
        format!(r#"inj{{SortFloat{{}}, SortKItem{{}}}}(\dv{{SortFloat{{}}}}("{text}"))"#)
    };
    let item = |text: &str| format!("LblSetItem{{}}({})", float(text));
    let both = |left: &str, right: &str| {
        format!("Lbl'Unds'Set'Unds'{{}}({}, {})", item(left), item(right))
    };
    let written_sign = (WRITTEN_SIGN.0.to_owned(), WRITTEN_SIGN.1.to_owned());

    let start = format!("diffS{{}}({}, {})", item("0.0"), item("-0.0"));
    let end = format!("doneS{{}}({})", item("0.0"));
    let default = read_leaves(&definition, &start, ReadingMode::Default);
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == internal_term(&definition, &end) && readings.contains(&written_sign)),
        "{default:#?}"
    );
    let strict = read_leaves(&definition, &start, ReadingMode::Strict);
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term != internal_term(&definition, &end)
                && readings.is_empty()
                && point == WRITTEN_SIGN.0),
        "{strict:#?}"
    );

    let controls = [
        (
            format!("diffS{{}}({}, {})", both("0.0", "1.0"), item("1.0")),
            format!("doneS{{}}({})", item("0.0")),
        ),
        (
            format!("diffS{{}}({}, {})", item("0.0"), item("1.0")),
            format!("doneS{{}}({})", item("0.0")),
        ),
        (
            format!("diffS{{}}({}, {})", item("0.0"), item("0.0")),
            "doneS{}(Lbl'Stop'Set{}())".to_owned(),
        ),
    ];
    // The controls read no row at the hook: a strict run gets past it to the end `doneS(..)`, a
    // constructor term, and stops there at the count's point, which the end asks (ruling a8;
    // re-recorded from a strict run stopping nowhere).
    for (start, end) in &controls {
        let leaves = read_leaves(&definition, start, ReadingMode::Default);
        assert!(
            matches!(leaves.as_slice(), [(term, readings, None)]
                if *term == internal_term(&definition, end)
                    && !readings.contains(&written_sign)),
            "{start} Default: {leaves:#?}"
        );
        let leaves = read_leaves(&definition, start, ReadingMode::Strict);
        assert!(
            matches!(leaves.as_slice(), [(term, readings, Some(point))]
                if *term == internal_term(&definition, end)
                    && readings.is_empty()
                    && point == "constructor-term-value-count"),
            "{start} Strict: {leaves:#?}"
        );
    }
}

/// constructor-terms-finite (kk:t710-ctor-terms-finite, decided `generated`): the rule
/// `chk(X, X) => found` attempted on `chk(Y, s(Y))` asks `Y = s(Y)`, which has no solution only
/// where `s`'s terms are finite (under `one-step` an element `e = s(e)` satisfies every written
/// pattern). A default-mode run takes `generated`, records it, and finds the rule does not
/// apply; a strict run stops at the attempt. Moved: the occurs check refuted the equation with
/// no record and a strict run went on (ticket krust-constructor-attribute-sites). `SortT` writes
/// no no junk, which `generated` restricts (kk:t710-ctor-terms-finite (5)), so the refutation
/// rests on kk:t396-ctor-attribute-alone's `constructors-unless-equated` too: a default run
/// records both, a strict run stops at both together (OVLREC-4924).
#[test]
fn the_occurs_check_records_constructor_terms_finite() {
    let definition = load(
        r#"
  sort SortT{} []
  sort SortC{} []
  symbol z{}() : SortT{} [constructor{}(), functional{}()]
  symbol s{}(SortT{}) : SortT{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(Val:SortT{}, \equals{SortT{}, R}(Val:SortT{}, z{}())) []
  axiom{R} \exists{R}(Val:SortT{}, \equals{SortT{}, R}(Val:SortT{}, s{}(K0:SortT{}))) []
  symbol chk{}(SortT{}, SortT{}) : SortC{} [constructor{}()]
  symbol found{}() : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(chk{}(X:SortT{}, X:SortT{}), \top{SortC{}}()),
      found{}()) [label{}("check")]
"#,
    );
    let start = "chk{}(Y:SortT{}, s{}(Y:SortT{}))";
    let generated = (
        "constructor-terms-finite".to_owned(),
        "generated".to_owned(),
    );
    let no_junk = (
        "constructor-attribute-meaning".to_owned(),
        "constructors-unless-equated".to_owned(),
    );
    let initial = internal_term(&definition, start);
    let default = read_leaves(&definition, start, ReadingMode::Default);
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == initial && readings.contains(&generated) && readings.contains(&no_junk)),
        "{default:#?}"
    );
    let strict = read_leaves(&definition, start, ReadingMode::Strict);
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term == initial
                && readings.is_empty()
                && point == "constructor-attribute-meaning, constructor-terms-finite"),
        "{strict:#?}"
    );
}

/// constructor-terms-finite at a cycle through both `kseq` and another free constructor:
/// `chk(X, X) => found` attempted on `chk(Y, kseq(s(Y), dotk))` asks `Y = kseq(s(Y), .K)`, which
/// has no solution only where `s`'s terms are finite (kk:t710-ctor-terms-finite's `generated`)
/// and every element of `K` a finite sequence (kk:t104-kseq-attributes (c), `free-sequences`).
/// A default-mode run takes both, records both, and finds the rule does not apply; a strict run
/// stops at constructor-terms-finite. A cycle through `kseq` alone reads `free-sequences` only.
/// `s`'s sort `SortKItem` writes no no junk, so the refutation rests on kk:t396's
/// `constructors-unless-equated` too, recorded beside them and joint with
/// constructor-terms-finite in a strict stop (OVLREC-4924).
#[test]
fn a_cycle_through_kseq_and_a_constructor_records_both_readings() {
    let definition = load(
        r#"
  sort SortK{} []
  sort SortKItem{} []
  sort SortC{} []
  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}()]
  symbol dotk{}() : SortK{} [constructor{}(), functional{}()]
  symbol s{}(SortK{}) : SortKItem{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(Val:SortKItem{}, \equals{SortKItem{}, R}(Val:SortKItem{}, s{}(K0:SortK{}))) []
  symbol chk{}(SortK{}, SortK{}) : SortC{} [constructor{}()]
  symbol found{}() : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(chk{}(X:SortK{}, X:SortK{}), \top{SortC{}}()),
      found{}()) [label{}("check")]
"#,
    );
    let start = "chk{}(Y:SortK{}, kseq{}(s{}(Y:SortK{}), dotk{}()))";
    let generated = (
        "constructor-terms-finite".to_owned(),
        "generated".to_owned(),
    );
    let free_sequences = (
        "k-sequence-freeness".to_owned(),
        "free-sequences".to_owned(),
    );
    let initial = internal_term(&definition, start);
    let default = read_leaves(&definition, start, ReadingMode::Default);
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
        if *term == initial
            && readings.contains(&generated)
            && readings.contains(&free_sequences)
            && readings.contains(&(
                "constructor-attribute-meaning".to_owned(),
                "constructors-unless-equated".to_owned(),
            ))),
        "{default:#?}"
    );
    let strict = read_leaves(&definition, start, ReadingMode::Strict);
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term == initial
                && readings.is_empty()
                && point == "constructor-attribute-meaning, constructor-terms-finite"),
        "{strict:#?}"
    );
}

/// A `MAP.Map` sort of `KItem`s with `MAP.lookupOrDefault` (`lookupMap`), `MAP.inclusion`
/// (`inclMap`), `MAP.difference` (`diffMap`) and `MAP.updateAll` (`updMap`), each applied by a
/// rule from a start of its own (`lk`, `inc`, `dif`, `upd`); the constructor `c`, declared without
/// `functional{}()` and with no sentence stating its one value, and `d`, `e`, `f`, whose one
/// value an F1 sentence states.
const IDENTITY_MAP_TEXT: &str = r#"
  sort SortKItem{} []
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortP{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortP{}, SortKItem{}}(From:SortP{})))
      [subsort{SortP{}, SortKItem{}}()]
  symbol c{}() : SortP{} [constructor{}()]
  symbol d{}() : SortP{} [constructor{}()]
  symbol e{}() : SortP{} [constructor{}()]
  symbol f{}() : SortP{} [constructor{}()]
  axiom{R} \exists{R}(Val:SortP{}, \equals{SortP{}, R}(Val:SortP{}, d{}())) []
  axiom{R} \exists{R}(Val:SortP{}, \equals{SortP{}, R}(Val:SortP{}, e{}())) []
  axiom{R} \exists{R}(Val:SortP{}, \equals{SortP{}, R}(Val:SortP{}, f{}())) []
  hooked-sort SortMap{}
    [hook{}("MAP.Map"), unit{}(Lbl'Stop'Map{}()), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()),
     concat{}(Lbl'Unds'Map'Unds'{}())]
  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  hooked-symbol lookupMap{}(SortMap{}, SortKItem{}, SortKItem{}) : SortKItem{}
    [function{}(), total{}(), hook{}("MAP.lookupOrDefault")]
  hooked-symbol inclMap{}(SortMap{}, SortMap{}) : SortBool{}
    [function{}(), total{}(), hook{}("MAP.inclusion")]
  hooked-symbol diffMap{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.difference")]
  hooked-symbol updMap{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.updateAll")]
  sort SortC{} []
  symbol doneK{}(SortKItem{}) : SortC{} [constructor{}()]
  symbol doneB{}(SortBool{}) : SortC{} [constructor{}()]
  symbol doneM{}(SortMap{}) : SortC{} [constructor{}()]
  symbol lk{}(SortMap{}, SortKItem{}, SortKItem{}) : SortC{} [constructor{}()]
  symbol inc{}(SortMap{}, SortMap{}) : SortC{} [constructor{}()]
  symbol dif{}(SortMap{}, SortMap{}) : SortC{} [constructor{}()]
  symbol upd{}(SortMap{}, SortMap{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(lk{}(M:SortMap{}, K:SortKItem{}, D:SortKItem{}), \top{SortC{}}()),
      doneK{}(lookupMap{}(M:SortMap{}, K:SortKItem{}, D:SortKItem{}))) [label{}("lk")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(inc{}(L:SortMap{}, R:SortMap{}), \top{SortC{}}()),
      doneB{}(inclMap{}(L:SortMap{}, R:SortMap{}))) [label{}("inc")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(dif{}(L:SortMap{}, R:SortMap{}), \top{SortC{}}()),
      doneM{}(diffMap{}(L:SortMap{}, R:SortMap{}))) [label{}("dif")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(upd{}(L:SortMap{}, R:SortMap{}), \top{SortC{}}()),
      doneM{}(updMap{}(L:SortMap{}, R:SortMap{}))) [label{}("upd")]
"#;

/// The KItem `inj{SortP{}, SortKItem{}}(name())`.
fn p_item(name: &str) -> String {
    format!("inj{{SortP{{}}, SortKItem{{}}}}({name}{{}}())")
}

/// The map of `bindings`, `key |-> value` each, concatenated with `rest` where given.
fn map_of(bindings: &[(&str, &str)], rest: Option<&str>) -> String {
    bindings
        .iter()
        .map(|(key, value)| format!("Lbl'UndsPipe'-'-GT-Unds'{{}}({key}, {value})"))
        .chain(rest.map(str::to_owned))
        .reduce(|left, right| format!("Lbl'Unds'Map'Unds'{{}}({left}, {right})"))
        .unwrap_or_else(|| "Lbl'Stop'Map{}()".to_owned())
}

const ONE_VALUE_READING: (&str, &str) = ("constructor-term-value-count", "one-value");

fn one_value_reading() -> (String, String) {
    (
        ONE_VALUE_READING.0.to_owned(),
        ONE_VALUE_READING.1.to_owned(),
    )
}

/// The hook `hook` on `arguments`, the rule's application of it from `start`, answers `end`
/// only by reading `c()` as one element (kk:t400-ctor-functional's `one-value`): a default-mode
/// run reaches `end` and records `one-value`, a strict run stops at constructor-term-value-count
/// short of `end` taking no reading, and the hook evaluated outside every run's scope leaves the
/// application unevaluated.
fn assert_hook_reads_one_value(
    definition: &BackendDefinition,
    start: &str,
    end: &str,
    hook: &str,
    arguments: &[&str],
) {
    let end_term = internal_term(definition, end);
    let default = read_leaves(definition, start, ReadingMode::Default);
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == end_term && readings.contains(&one_value_reading())),
        "{start}: {default:#?}"
    );
    let strict = read_leaves(definition, start, ReadingMode::Strict);
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term != end_term
                && readings.is_empty()
                && point == "constructor-term-value-count"),
        "{start}: {strict:#?}"
    );
    let arguments: Vec<_> = arguments
        .iter()
        .map(|argument| internal_term(definition, argument))
        .collect();
    let outside = k_rust_backend::builtin::evaluate_hook(hook, &arguments);
    assert!(
        !matches!(
            outside,
            Ok(Ok(k_rust_backend::builtin::BuiltinResult::Value(_)))
        ),
        "{start}: no scope: {outside:?}"
    );
    // The control: the same evaluation in a default-mode scope gives the value, reading
    // `one-value`, so the application left above is left for want of that reading alone.
    let default = ReadingScope::enter(ReadingMode::Default);
    let inside = k_rust_backend::builtin::evaluate_hook(hook, &arguments);
    assert!(
        matches!(
            inside,
            Ok(Ok(k_rust_backend::builtin::BuiltinResult::Value(_)))
        ),
        "{start}: default scope: {inside:?}"
    );
    assert!(
        default
            .readings()
            .iter()
            .any(|reading| (reading.parameter, reading.reading) == ONE_VALUE_READING),
        "{start}: default scope"
    );
}

/// The hook's application from `start` gives no answer, whatever `c()` denotes, for a cause
/// other than the one-value its answer would rest on: both modes leave it as `left` (the
/// rule's right side), and the hook itself, at `arguments`, records nothing and does not stop
/// ([`assert_hook_asks_nothing`]). The run's leaf `left` is an end under a constructor, which
/// asks the count (ruling a8, asked at an end; re-recorded from no reading and no strict stop):
/// a default run records `one-value` from the end alone, and a strict run gets past the step to
/// `left` and stops there, at the count's point.
fn assert_hook_gives_no_answer(
    definition: &BackendDefinition,
    start: &str,
    left: &str,
    hook: &str,
    arguments: &[&str],
) {
    let left_term = internal_term(definition, left);
    let default = read_leaves(definition, start, ReadingMode::Default);
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == left_term && *readings == [one_value_reading()]),
        "{start} Default: {default:#?}"
    );
    let strict = read_leaves(definition, start, ReadingMode::Strict);
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term == left_term
                && readings.is_empty()
                && point == "constructor-term-value-count"),
        "{start} Strict: {strict:#?}"
    );
    assert_hook_asks_nothing(definition, hook, arguments);
}

/// [`assert_hook_gives_no_answer`] at the hook itself, for arguments a run without a solver does
/// not reach (a step whose result holds an opaque map rest halts for want of one): `hook` on
/// `arguments` gives no value in a default-mode scope, which records nothing, in a strict one,
/// which does not stop, and outside every scope.
fn assert_hook_asks_nothing(definition: &BackendDefinition, hook: &str, arguments: &[&str]) {
    use k_rust_backend::builtin::{BuiltinResult, evaluate_hook};
    let arguments: Vec<_> = arguments
        .iter()
        .map(|argument| internal_term(definition, argument))
        .collect();
    let valued = |result: &_| matches!(result, Ok(Ok(BuiltinResult::Value(_))));
    let default = ReadingScope::enter(ReadingMode::Default);
    let result = evaluate_hook(hook, &arguments);
    assert!(!valued(&result), "{hook} default: {result:?}");
    assert!(default.readings().is_empty(), "{hook} default");
    drop(default);
    let strict = ReadingScope::enter(ReadingMode::Strict);
    let result = evaluate_hook(hook, &arguments);
    assert!(!valued(&result), "{hook} strict: {result:?}");
    assert_eq!(strict.opened(), None, "{hook} strict");
    drop(strict);
    let result = evaluate_hook(hook, &arguments);
    assert!(!valued(&result), "{hook} no scope: {result:?}");
}

/// constructor-term-value-count at `MAP.lookupOrDefault` and `MAP.inclusion`: the value bound to
/// `c()` in `c() |-> d()` is the lookup's value, and `c() |-> d()` is included in `c() |-> d() e()
/// |-> f()`, only where `c()` denotes at most one element (under `at-least-one` the key operand
/// may be another element of `c()` than the bound one, giving the default and `false`). A
/// default-mode run records `one-value`, a strict run stops, no scope leaves each unevaluated.
#[test]
fn lookup_or_default_and_map_inclusion_read_a_constructors_one_value() {
    let definition = load(IDENTITY_MAP_TEXT);
    let (c, d, e, f) = (p_item("c"), p_item("d"), p_item("e"), p_item("f"));
    let bound = map_of(&[(&c, &d)], None);
    assert_hook_reads_one_value(
        &definition,
        &format!("lk{{}}({bound}, {c}, {e})"),
        &format!("doneK{{}}({d})"),
        "MAP.lookupOrDefault",
        &[&bound, &c, &e],
    );
    let larger = map_of(&[(&c, &d), (&e, &f)], None);
    assert_hook_reads_one_value(
        &definition,
        &format!("inc{{}}({bound}, {larger})"),
        r#"doneB{}(\dv{SortBool{}}("true"))"#,
        "MAP.inclusion",
        &[&bound, &larger],
    );
}

/// constructor-term-value-count at `MAP.difference` and `MAP.updateAll`: `c() |-> d() e() |->
/// f()` without `c() |-> d()` is `e() |-> f()`, and updated by `c() |-> e()` replaces `c()`'s
/// binding, only where `c()` denotes at most one element. A default-mode run records
/// `one-value`, a strict run stops, no scope leaves each unevaluated.
///
/// Where a later binding leaves the hook undecided the answer rests on nothing, and the
/// reading is not asked: `MAP.difference` with a binding removed at `c()` beside one whose
/// values `V` and `W` may or may not be equal (both orders of the two keys, so that the removal
/// is decided before and after the undecided binding). Both modes leave the application, and
/// the hook records nothing and does not stop; the run stops only at its end, which asks the
/// count ([`assert_hook_gives_no_answer`]). Moved: the hook asked at the removal, before
/// the later binding, so that a strict run stopped and a default-mode one recorded `one-value`
/// where the hook then gave no answer.
#[test]
fn map_difference_and_update_all_read_a_constructors_one_value_only_where_they_answer() {
    let definition = load(IDENTITY_MAP_TEXT);
    let (c, d, e, f) = (p_item("c"), p_item("d"), p_item("e"), p_item("f"));
    let both = map_of(&[(&c, &d), (&e, &f)], None);
    let removed = map_of(&[(&c, &d)], None);
    assert_hook_reads_one_value(
        &definition,
        &format!("dif{{}}({both}, {removed})"),
        &format!("doneM{{}}({})", map_of(&[(&e, &f)], None)),
        "MAP.difference",
        &[&both, &removed],
    );
    let update = map_of(&[(&c, &e)], None);
    assert_hook_reads_one_value(
        &definition,
        &format!("upd{{}}({both}, {update})"),
        &format!("doneM{{}}({})", map_of(&[(&c, &e), (&e, &f)], None)),
        "MAP.updateAll",
        &[&both, &update],
    );

    let (v, w) = ("V:SortKItem{}", "W:SortKItem{}");
    for (removal, undecided) in [(&c, &e), (&e, &c)] {
        // The removal's key or value is `c()`: removed at `c() |-> d()`, or at `e() |-> c()`.
        let (key, value) = if removal == &c { (&c, &d) } else { (&e, &c) };
        let left = map_of(&[(key, value), (undecided, v)], None);
        let right = map_of(&[(key, value), (undecided, w)], None);
        assert_hook_gives_no_answer(
            &definition,
            &format!("dif{{}}({left}, {right})"),
            &format!("doneM{{}}(diffMap{{}}({left}, {right}))"),
            "MAP.difference",
            &[left.as_str(), right.as_str()],
        );
    }
}

/// `MAP.updateAll` replacing `c()`'s binding with updates whose opaque rest leaves the untouched
/// binding of `e()` undecided gives no answer, so its answer rests on nothing and the reading
/// is not asked: in a default-mode scope it records nothing, in a strict one it does not stop
/// (at the hook: a run without a solver halts before it, at the step's definedness). Moved: the
/// hook asked at the shared key `c()`, before it knew the update could not be applied.
#[test]
fn map_update_all_left_undecided_by_an_opaque_rest_asks_no_one_value() {
    let definition = load(IDENTITY_MAP_TEXT);
    let (c, d, e, f) = (p_item("c"), p_item("d"), p_item("e"), p_item("f"));
    let both = map_of(&[(&c, &d), (&e, &f)], None);
    let open_update = map_of(&[(&c, &e)], Some("Rest:SortMap{}"));
    assert_hook_asks_nothing(&definition, "MAP.updateAll", &[&both, &open_update]);
}

/// A rewrite rule `marked` (`a() => b()`) and a function equation `f() = c()` that list
/// `hookless-token-beyond-regex=element` (`kRustAxiomReadings`, which the frontend writes on an
/// axiom holding `#token(t, S)` at a hookless sort whose token productions match no `t`), and
/// a rule `plain` (`b() => c()`) that lists nothing.
const AXIOM_READINGS_TEXT: &str = r#"
  sort SortS{} []
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  symbol c{}() : SortS{} [constructor{}(), functional{}()]
  symbol g{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol f{}() : SortS{} [function{}()]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(a{}(), \top{SortS{}}()),
      \and{SortS{}}(b{}(), \top{SortS{}}())
  ) [label{}("marked"), kRustAxiomReadings{}("hookless-token-beyond-regex", "element")]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(b{}(), \top{SortS{}}()),
      \and{SortS{}}(c{}(), \top{SortS{}}())
  ) [label{}("plain")]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \top{R}()),
      \equals{SortS{}, R}(f{}(), \and{SortS{}}(c{}(), \top{SortS{}}()))
  ) [label{}("feq"), kRustAxiomReadings{}("hookless-token-beyond-regex", "element")]
"#;

/// Whether `reason` names the point of `hookless-token-beyond-regex`.
fn names_beyond_regex_row(reason: &IndeterminateReason) -> bool {
    matches!(
        reason,
        IndeterminateReason::OpenPoint { points, .. }
            if *points ==OpenPoint::HOOKLESS_TOKEN_BEYOND_REGEX
    )
}

/// hookless-token-beyond-regex (kk:t443-hookless-token-beyond-regex, decided element): the
/// frontend writes `#token("t", "S")` at a hookless sort as a domain value, where the sort's
/// token productions match no `t`, and lists the reading it took on the axiom; each step by that
/// axiom rests on it, and no other. A default run takes the step `a() => b()` and records
/// `element`, then steps by `plain`, which adds nothing; a strict run stops at `a()` naming the
/// row, before the step; a run from `b()`, through `plain` alone, records no reading of the row
/// (precision), only its end's count.
#[test]
fn a_step_by_an_axiom_listing_a_reading_records_it_and_a_strict_run_stops_there() {
    let definition = load(AXIOM_READINGS_TEXT);
    let element = k_rust_backend::open_point::HOOKLESS_TOKEN_ELEMENT;
    let c = internal_term(&definition, "c{}()");
    let default = run(&definition, "a{}()", ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if leaf.pattern.term == c
                && matches!(leaf.halt_reason, HaltReason::Stuck)
                && leaf.readings().contains(&element)
        ),
        "{default:#?}"
    );
    let strict = run(&definition, "a{}()", ReadingMode::Strict);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, "a{}()")
                && matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                    if names_beyond_regex_row(reason))
                && leaf.readings().is_empty()
        ),
        "{strict:#?}"
    );
    // `plain` reads no row; its end `c()` asks the count (ruling a8, asked at an end;
    // re-recorded from no strict stop): both modes get past the step to `c()`.
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert!(
            steps_to_an_end_asking_only_the_count(&definition, "b{}()", &c, mode),
            "{mode:?}: {:#?}",
            run(&definition, "b{}()", mode)
        );
    }
}

/// The equation `feq` (`f() = c()`) lists the reading too: a default run evaluates `g(f())` to
/// `g(c())` by it and records `element`; a strict run stops at the application naming the row,
/// taking no reading.
#[test]
fn an_equation_listing_a_reading_records_it_where_it_applies() {
    let definition = load(AXIOM_READINGS_TEXT);
    let element = k_rust_backend::open_point::HOOKLESS_TOKEN_ELEMENT;
    let default = run(&definition, "g{}(f{}())", ReadingMode::Default);
    assert!(
        matches!(
            default.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, "g{}(c{}())")
                && leaf.readings().contains(&element)
        ),
        "{default:#?}"
    );
    let strict = run(&definition, "g{}(f{}())", ReadingMode::Strict);
    assert!(
        matches!(
            strict.as_slice(),
            [leaf] if matches!(&leaf.halt_reason, HaltReason::Simplification(
                    k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. })
                    if *points ==OpenPoint::HOOKLESS_TOKEN_BEYOND_REGEX)
                && !leaf.readings().contains(&element)
        ),
        "{strict:#?}"
    );
}

/// An axiom whose `kRustAxiomReadings` names no registry reading states something unknown, and
/// the load refuses it.
#[test]
fn an_axiom_listing_no_registry_reading_is_refused() {
    let source = r#"[]
module MAIN
  sort SortS{} []
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(a{}(), \top{SortS{}}()),
      \and{SortS{}}(b{}(), \top{SortS{}}())
  ) [label{}("marked"), kRustAxiomReadings{}("hookless-token-beyond-regex", "no-such")]
endmodule []
"#;
    let syntax = parse_definition(source).expect("the definition parses");
    assert!(BackendDefinition::internalize(&syntax, "MAIN").is_err());
}

/// The critical-pair check takes no reading, so an equation listing one (`feq`) is paired with
/// no equation and reported on its own, naming the row (`UnjoinedReason::AxiomReading`), as an
/// equation holding an open literal is: no overlap verdict rests on the reading.
#[test]
fn the_critical_pair_check_pairs_an_equation_listing_a_reading_with_nothing() {
    use k_rust_backend::confluence::{CheckScope, UnjoinedReason};
    let definition = load(AXIOM_READINGS_TEXT);
    let claims = definition.value_claims_in_scope(CheckScope::All);
    assert!(
        claims.unjoined().iter().any(|pair| {
            pair.first.attributes.unique_id == "feq"
                && pair.reason == UnjoinedReason::AxiomReading("hookless-token-beyond-regex")
        }),
        "{:?}",
        claims.unjoined()
    );
}

/// A claim listing a reading of its K text (`kRustAxiomReadings`) is not proven, in either mode:
/// a proof has no channel for the reading yet, so the claim is refused naming the row and the
/// ticket (krust-hookless-dv-reading-claims). The same claim without the list is proven.
#[test]
fn a_claim_listing_a_reading_is_refused_naming_the_row() {
    let definition = load(&format!(
        r#"{AXIOM_READINGS_TEXT}
  alias weakAlwaysFinally{{S}}(S) : S where weakAlwaysFinally{{S}}(@X:S) := @X:S []
  claim{{}} \implies{{SortS{{}}}}(
      \and{{SortS{{}}}}(b{{}}(), \top{{SortS{{}}}}()),
      weakAlwaysFinally{{SortS{{}}}}(\and{{SortS{{}}}}(c{{}}(), \top{{SortS{{}}}}()))
  ) [label{{}}("listing"), kRustAxiomReadings{{}}("hookless-token-beyond-regex", "element")]
  claim{{}} \implies{{SortS{{}}}}(
      \and{{SortS{{}}}}(b{{}}(), \top{{SortS{{}}}}()),
      weakAlwaysFinally{{SortS{{}}}}(\and{{SortS{{}}}}(c{{}}(), \top{{SortS{{}}}}()))
  ) [label{{}}("plain-claim")]
"#
    ));
    let claim = |label: &str| {
        definition
            .reachability_claims()
            .iter()
            .find(|claim| claim.attributes.label.as_deref() == Some(label))
            .unwrap_or_else(|| panic!("the claim {label} exists"))
    };
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let prove = |label: &str| {
            k_rust_backend::proof::prove_claim(
                &definition,
                claim(label),
                &[],
                k_rust_backend::proof::ProofOptions {
                    reading_mode: mode,
                    ..k_rust_backend::proof::ProofOptions::default()
                },
                &k_rust_backend::smt::NoSolver,
            )
        };
        let refused = prove("listing").expect_err("the claim is refused");
        let message = refused.to_string();
        assert!(
            message.contains("hookless-token-beyond-regex")
                && message.contains("krust-hookless-dv-reading-claims"),
            "{mode:?}: {message}"
        );
        assert!(prove("plain-claim").is_ok(), "{mode:?}");
    }
}

/// `predicate` simplified in a scope of `mode` (in none for `None`), with the readings the scope
/// recorded and the point it stopped at; the simplification's error is `None`.
fn simplified_in(
    definition: &BackendDefinition,
    predicate: &k_rust_backend::rule::Predicate,
    mode: Option<ReadingMode>,
) -> (
    Option<k_rust_backend::rule::Predicate>,
    Vec<ParameterReading>,
    Option<OpenPoints>,
) {
    let scope = mode.map(ReadingScope::enter);
    let result = crate::support::unstopped::simplify_predicate_with_solver(
        definition,
        predicate,
        &[],
        k_rust_backend::simplify::SimplificationOptions::default(),
        &k_rust_backend::smt::NoSolver,
    )
    .ok();
    let (readings, opened) = scope.map_or((Vec::new(), None), |scope| {
        (scope.readings(), scope.opened())
    });
    (result, readings, opened)
}

/// hookless-token-beyond-regex at the predicate simplifier: a predicate equation listing a
/// reading of its K text, `\equals(f(X), X) = \bottom`, states its instance only under
/// `element`. Where its `requires` holds (here always), a default-mode scope applies it and
/// records the reading; a strict scope stops naming the row, taking none; work outside every
/// run leaves the predicate as written (`simplify::axiom_readings_verdict`).
#[test]
fn a_predicate_equation_listing_a_reading_applies_only_where_it_is_taken() {
    let definition = load(
        r#"
  hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
  symbol f{}(SortS{}) : SortS{} [function{}(), total{}()]
  axiom{R, Q} \implies{R}(
      \top{R}(),
      \equals{Q, R}(
          \equals{SortS{}, Q}(f{}(X:SortS{}), X:SortS{}),
          \and{Q}(\bottom{Q}(), \top{Q}())
      )
  ) [label{}("marked-predicate"), simplification{}(),
     kRustAxiomReadings{}("hookless-token-beyond-regex", "element")]
"#,
    );
    let predicate = k_rust_backend::rule::Predicate::Equals(
        internal_term(&definition, r#"f{}(\dv{SortS{}}("value"))"#),
        internal_term(&definition, r#"\dv{SortS{}}("value")"#),
    );
    let element = k_rust_backend::open_point::HOOKLESS_TOKEN_ELEMENT;
    let (default, readings, opened) =
        simplified_in(&definition, &predicate, Some(ReadingMode::Default));
    assert_eq!(default, Some(k_rust_backend::rule::Predicate::False));
    assert!(readings.contains(&element), "{readings:?}");
    assert_eq!(opened, None);
    let (strict, readings, opened) =
        simplified_in(&definition, &predicate, Some(ReadingMode::Strict));
    assert_ne!(strict, Some(k_rust_backend::rule::Predicate::False));
    assert!(!readings.contains(&element), "{readings:?}");
    assert_eq!(opened, Some(OpenPoint::HOOKLESS_TOKEN_BEYOND_REGEX.into()));
    let (outside, _, _) = simplified_in(&definition, &predicate, None);
    assert!(
        outside.is_some() && outside != Some(k_rust_backend::rule::Predicate::False),
        "{outside:?}"
    );
}

/// hookless-token-beyond-regex at the deferred atom's decision (`deferred`): the function
/// equation `mf(X) = X +Int 1` and the ceil axiom `⌈pd(I1, I2)⌉ = (I2 =/=Int 0)` each list
/// `element` (an axiom: a `simplification` ceil claim at the unhooked `pd` is withheld,
/// kk:t217-simp-ens). The atom `Defined(mf(-1))`, decided by one function step, and `Defined(pd(X, 2))`,
/// decided by the ceil equation's folded condition, are established in a default-mode scope,
/// which records the reading; a strict scope stops naming the row and leaves each undecided, as
/// does work outside every run.
#[test]
fn a_deferred_atom_is_decided_by_an_equation_listing_a_reading_only_where_it_is_taken() {
    let definition = load(
        r#"
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-symbol plus{}(SortInt{}, SortInt{}) : SortInt{}
      [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
  hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
      [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
  symbol mf{}(SortInt{}) : SortInt{} [function{}()]
  symbol pd{}(SortInt{}, SortInt{}) : SortInt{} [function{}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, VarX:SortInt{}), \top{R}())),
      \equals{SortInt{}, R}(
          mf{}(X0:SortInt{}),
          \and{SortInt{}}(plus{}(VarX:SortInt{}, \dv{SortInt{}}("1")), \top{SortInt{}}())
      )
  ) [label{}("marked-step"), kRustAxiomReadings{}("hookless-token-beyond-regex", "element")]
  axiom{R} \implies{R}(\top{R}(), \equals{R, R}(
      \ceil{SortInt{}, R}(pd{}(I1:SortInt{}, I2:SortInt{})),
      \and{R}(
          \equals{SortBool{}, R}(
              neInt{}(I2:SortInt{}, \dv{SortInt{}}("0")),
              \dv{SortBool{}}("true")
          ),
          \top{R}()
      )
  )) [label{}("marked-ceil"),
      kRustAxiomReadings{}("hookless-token-beyond-regex", "element")]
"#,
    );
    let element = k_rust_backend::open_point::HOOKLESS_TOKEN_ELEMENT;
    for subject in [
        r#"mf{}(\dv{SortInt{}}("-1"))"#,
        r#"pd{}(X:SortInt{}, \dv{SortInt{}}("2"))"#,
    ] {
        let atom = k_rust_backend::rule::Predicate::Defined(internal_term(&definition, subject));
        let (default, readings, opened) =
            simplified_in(&definition, &atom, Some(ReadingMode::Default));
        assert_eq!(
            default,
            Some(k_rust_backend::rule::Predicate::True),
            "{subject}"
        );
        assert!(readings.contains(&element), "{subject}: {readings:?}");
        assert_eq!(opened, None, "{subject}");
        let (strict, readings, opened) =
            simplified_in(&definition, &atom, Some(ReadingMode::Strict));
        assert_ne!(
            strict,
            Some(k_rust_backend::rule::Predicate::True),
            "{subject}"
        );
        assert!(!readings.contains(&element), "{subject}: {readings:?}");
        assert_eq!(
            opened,
            Some(OpenPoint::HOOKLESS_TOKEN_BEYOND_REGEX.into()),
            "{subject}"
        );
        let (outside, _, _) = simplified_in(&definition, &atom, None);
        assert_ne!(
            outside,
            Some(k_rust_backend::rule::Predicate::True),
            "{subject}"
        );
    }
}

/// [`simple_index_list_with`] (SIMPLE's index lists, `SortBots` below `SortIds`) and the array
/// equation's index `lookup_index`, with SIMPLE's receiver heating in miniature as in
/// [`simple_heating_text`]: `lv(get(E, H)) => heated(E) requires isval(E) = false` beside
/// `lv(look(N)) => loc(N)`; `extra` is appended. The overload axioms write their equations
/// where `overloads_written` says ([`simple_index_list_with`]).
fn simple_split_heating_text(
    lookup_index: &str,
    extra: &str,
    overloads_written: bool,
) -> BackendDefinition {
    load(&format!(
        r#"{}
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  symbol lv{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol loc{{}}(SortNum{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol heated{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol isval{{}}(SortExp{{}}) : SortBool{{}} [function{{}}(), functional{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, inj{{SortVal{{}}, SortExp{{}}}}(V:SortVal{{}})), \top{{R}}())),
      \equals{{SortBool{{}}, R}}(isval{{}}(X0:SortExp{{}}), \and{{SortBool{{}}}}(\dv{{SortBool{{}}}}("true"), \top{{SortBool{{}}}}()))
  ) [label{{}}("isval-val")]
  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(lv{{}}(look{{}}(N:SortNum{{}})), \top{{SortExp{{}}}}()),
      \and{{SortExp{{}}}}(loc{{}}(N:SortNum{{}}), \top{{SortExp{{}}}}())) [label{{}}("lookup")]
  axiom{{}} \rewrites{{SortExp{{}}}}(
      \and{{SortExp{{}}}}(lv{{}}(get{{}}(E:SortExp{{}}, H:SortIdx{{}})),
          \equals{{SortBool{{}}, SortExp{{}}}}(\dv{{SortBool{{}}}}("false"), isval{{}}(E:SortExp{{}}))),
      \and{{SortExp{{}}}}(heated{{}}(E:SortExp{{}}), \top{{SortExp{{}}}}())) [label{{}}("heat")]
{extra}
"#,
        simple_index_list_with(true, lookup_index, overloads_written)
    ))
}

/// k-rust-a8's ruling Q29 (2026-12-04) on MATRIXLEAF, SIMPLE's `matrix.simple` in miniature:
/// the run from `lv(look(5))` (SIMPLE's `lvalue(lookup(L))`) on [`simple_split_heating_text`].
///
/// `look(5)`'s root forms are `(look, ..)` and, through the array equation,
/// `(get, {inj from Val of arr}, {inj from Vals of vals(.., nil)})`. The split equation's left
/// side writes the index `vals(N1, vals(N2, Vs))`: compared argument by argument through the
/// overload family's bounded steps, `nil` meets `vals` at depth two, two families apart. So the
/// split does not step the form, the closure gains no form whose receiver is in `get`'s class,
/// and the heating rule's `isval(E) = false` is false at every related instance (`E` an
/// injection from `SortVal`): a default run steps by the lookup rule alone to `loc(5)`, stuck,
/// recording `congruence-apart`; a strict run stops at its start, taking no reading.
///
/// The two families' apartness is a separation, so it rests on kk:t407-overload-uncovered's
/// `overload-equal` whoever states the overload steps (k-rust-a8's ruling Q57 of 2026-12-04,
/// re-expected from Q35's reading-free written case): a written overload sentence is an
/// equation, and equations state no apartness, so even where the text writes every overload
/// equation, as kompile does, the default run records `overload-equal` and a strict run stops on
/// that point, as where only the attributes name the pairs (here `exps` over `vals`, whose axiom
/// writes the step at the empty tail alone, kk:t197-overload-ctor).
///
/// The causes, each a contrast that differs in it alone:
/// - a two-item array index (`[N, M]`), which the split's `[N1, N2, Vs]` meets: the split steps
///   the form to one whose receiver is `get(..)`, where `isval` is not refuted, and a default run
///   stops at its start on the unstated apartness of `get` and `look`;
/// - an anywhere equation with a variable side (`p(X, Y) = X`, the ruling's correction (b)):
///   every root class is unbounded and no form is compared, so the run stops at its start too.
#[test]
fn a_one_item_index_is_apart_from_the_split_index_through_the_overload_steps() {
    use k_rust_backend::matching::MissingFact;
    const INITIAL: &str = r#"lv{}(look{}(\dv{SortNum{}}("5")))"#;
    for overloads_written in [true, false] {
        let decided = simple_split_heating_text(ONE_ITEM_LOOKUP_INDEX, "", overloads_written);
        let start = internal_term(&decided, INITIAL);
        // Re-recorded (OVLCLEAN, k-rust-a8's criterion of 2026-12-04, its move toward undecided
        // accepted as sound): the family of `_,_` is not clean here, since `get` (declaring
        // `injective{}()`) heads the array-split equation and the member `vals` occurs under it
        // there. So no reading separates the two index lists, the split may step the form, and a
        // default run stops at its start on the unstated apartness of `get` and `look` at the
        // heating rule, recording no `overload-equal` (before, stuck at `loc(5)` under
        // `congruence-apart` and `overload-equal`).
        // TODO: `get` heads the array-split equation, so kk:t493's default (unless-equated)
        // states nothing of its injectivity. Under that default the family is clean, and the
        // run could later be decided with kk:t493 recorded.
        let default = run(&decided, INITIAL, ReadingMode::Default);
        assert!(
            matches!(
                default.as_slice(),
                [leaf] if leaf.pattern.term == start
                    && matches!(
                        &leaf.halt_reason,
                        HaltReason::Indeterminate(IndeterminateReason::UnstatedFact {
                            rule_id,
                            fact: MissingFact::Apartness { head, constructor, .. },
                            ..
                        }) if rule_id == "heat" && &**head == "get" && &**constructor == "look"
                    )
                    && !leaf.readings().contains(&OVERLOAD_EQUAL)
            ),
            "overloads written: {overloads_written}\n{default:#?}"
        );
        // Re-recorded with the default run (OVLCLEAN): a strict run is left at its start on the
        // same unstated apartness at the heating rule, taking nothing (before, it stopped there
        // on overload-uncovered-arguments).
        let strict = run(&decided, INITIAL, ReadingMode::Strict);
        assert!(
            matches!(
                strict.as_slice(),
                [leaf] if leaf.pattern.term == start
                    && matches!(
                        &leaf.halt_reason,
                        HaltReason::Indeterminate(IndeterminateReason::UnstatedFact {
                            rule_id,
                            fact: MissingFact::Apartness { head, constructor, .. },
                            ..
                        }) if rule_id == "heat" && &**head == "get" && &**constructor == "look"
                    )
                    && leaf.readings().is_empty()
            ),
            "overloads written: {overloads_written}\n{strict:#?}"
        );
    }

    let variable_side = r#"
  symbol p{}(SortExp{}, SortExp{}) : SortExp{} [anywhere{}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, X:SortExp{}), \and{R}(\in{SortExp{}, R}(X1:SortExp{}, Y:SortExp{}), \top{R}()))),
      \equals{SortExp{}, R}(p{}(X0:SortExp{}, X1:SortExp{}), \and{SortExp{}}(X:SortExp{}, \top{SortExp{}}()))
  ) [label{}("collapse"), anywhere{}()]
"#;
    for contrast in [
        simple_split_heating_text(TWO_ITEM_LOOKUP_INDEX, "", true),
        simple_split_heating_text(ONE_ITEM_LOOKUP_INDEX, variable_side, true),
    ] {
        let leaves = run(&contrast, INITIAL, ReadingMode::Default);
        assert!(
            matches!(
                leaves.as_slice(),
                [leaf] if leaf.pattern.term == internal_term(&contrast, INITIAL)
                    && matches!(leaf.halt_reason, HaltReason::Indeterminate(_))
                    && !leaf.readings().contains(&crate::support::CONGRUENCE_APART)
            ),
            "{leaves:#?}"
        );
    }
}

/// A match in `mode`'s scope over `definition`: its result, readings and opened points.
fn scoped_match(
    definition: &BackendDefinition,
    match_mode: MatchMode,
    mode: ReadingMode,
    pattern: &str,
    subject: &str,
) -> (MatchResult, Vec<ParameterReading>, Option<OpenPoints>) {
    let pattern = internal_term(definition, pattern);
    let subject = internal_term(definition, subject);
    let scope = ReadingScope::enter(mode);
    let result = match_terms_in_definition(match_mode, definition, &pattern, &subject);
    (result, scope.readings(), scope.opened())
}

/// A strict scope refutes after opening a point only where the refutation holds under every
/// reading of it (k-rust-a8's ruling Q52 of 2026-12-04), the side where it does not. In the
/// written closed family, `go(l(X, E))` against `go(r(c(), one()))`: the clash of `l(X, E)`
/// with `r(c(), one())` is refuted in default mode reading kk:t397's `functional-axiom` (the
/// rigid normal forms of `l` and `r`, anywhere heads whose one value rests on `functional{}()`
/// alone), and on kk:t407-overload-uncovered's `overload-equal`: the two lift to `q`, and the
/// lifted pair is refuted by decomposing `q`, which no written sentence states one way, so the
/// decomposition rests on `q`'s injectivity at uncovered arguments (re-recorded, OVLCLEAN-3:
/// before, the written steps let it read nothing). Strict mode takes neither reading, so it
/// must not refute: the match stops naming functional-attribute-meaning, the first point the
/// answer needs.
#[test]
fn a_strict_refutation_that_needs_the_opened_reading_stops_at_its_point() {
    let written = overload_family_text(true);
    let (pattern, subject) = (
        "go{}(l{}(X:SortInt{}, E:SortExp{}))",
        "go{}(r{}(c{}(), one{}()))",
    );
    for match_mode in [MatchMode::Rewrite, MatchMode::Evaluate] {
        let (result, readings, opened) =
            scoped_match(&written, match_mode, ReadingMode::Default, pattern, subject);
        assert!(
            matches!(result, MatchResult::Failed(FailReason::DifferentSymbols(_))),
            "{match_mode:?}: {result:?}"
        );
        assert_eq!(
            (readings, opened),
            (vec![FUNCTIONAL_AXIOM, OVERLOAD_EQUAL], None)
        );
        let (result, readings, opened) =
            scoped_match(&written, match_mode, ReadingMode::Strict, pattern, subject);
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{match_mode:?}: {result:?}"
        );
        assert_eq!(
            (readings, opened),
            (
                Vec::new(),
                Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
            )
        );
    }
}

/// The other side of [`a_strict_refutation_that_needs_the_opened_reading_stops_at_its_point`]
/// (Q52): a refutation the opened fact never enters stands in strict mode and records nothing.
/// `pair(c(), f(X))` against `pair(done(), c())`: the free constructors `c` and `done` clash,
/// apart by their written attributes in every reading of `f`'s `functional{}()`, so the match
/// fails in both modes, taking no reading and naming no point, though `f(X)` against `c()`
/// alone would ask functional-attribute-meaning (contrast: strict stops there).
///
/// Not pinned: with the arguments swapped, `pair(f(X), c())` against `pair(c(), done())`, the
/// matcher meets `f(X)` against `c()` first and asks the reading there before the clash
/// refutes the pair, so a default match records `functional-axiom` and a strict one notes the
/// stop beside its `Failed` (an over-record, left as a note of the OVERREC-4D hand-back).
#[test]
fn a_strict_refutation_the_opened_point_never_enters_stands_reading_nothing() {
    let extra = r#"
  symbol pair{}(SortExp{}, SortExp{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
  symbol f{}(SortExp{}) : SortExp{} [anywhere{}(), functional{}(), injective{}()]
"#;
    let written = overload_family_text_with(true, extra);
    for match_mode in [MatchMode::Rewrite, MatchMode::Evaluate] {
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (result, readings, opened) = scoped_match(
                &written,
                match_mode,
                mode,
                "pair{}(c{}(), f{}(X:SortExp{}))",
                "pair{}(done{}(), c{}())",
            );
            assert!(
                matches!(result, MatchResult::Failed(FailReason::DifferentSymbols(_))),
                "{match_mode:?} {mode:?}: {result:?}"
            );
            assert_eq!(
                (readings, opened),
                (Vec::new(), None),
                "{match_mode:?} {mode:?}"
            );
        }
    }
    // Contrast: the pair whose answer needs the reading stops in strict mode.
    let (result, readings, opened) = scoped_match(
        &written,
        MatchMode::Rewrite,
        ReadingMode::Strict,
        "f{}(X:SortExp{})",
        "c{}()",
    );
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
    assert_eq!(
        (readings, opened),
        (
            Vec::new(),
            Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
        )
    );
}

/// A text holding K's `Array` constructor as kompile declares it (domains.md:166): `arr` at
/// (`SortList{}`, `SortInt{}`, `SortKItem{}`) : `array`, a constructor with its written
/// no-confusion sentences (`load`), over the hooks `LIST.List` and `INT.Int`; `eqk` hooked
/// `KEQUAL.eq` at two `KItem`s; and the rule `test(X, Y) => done(eqk(X, Y))`. `array` is the
/// result sort's name, `SortArray` for K's `Array`.
fn array_pair_text(array: &str) -> BackendDefinition {
    load(&format!(
        r#"
  sort SortKItem{{}} []
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort {array}{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  axiom{{R}} \exists{{R}}(Value:SortKItem{{}},
      \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortInt{{}}, SortKItem{{}}}}(From:SortInt{{}})))
      [subsort{{SortInt{{}}, SortKItem{{}}}}()]
  axiom{{R}} \exists{{R}}(Value:SortKItem{{}},
      \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{{array}{{}}, SortKItem{{}}}}(From:{array}{{}})))
      [subsort{{{array}{{}}, SortKItem{{}}}}()]
  hooked-sort SortList{{}}
    [hook{{}}("LIST.List"), unit{{}}(Lbl'Stop'List{{}}()), element{{}}(LblListItem{{}}()),
     concat{{}}(Lbl'Unds'List'Unds'{{}}())]
  hooked-symbol Lbl'Stop'List{{}}() : SortList{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.unit")]
  hooked-symbol LblListItem{{}}(SortKItem{{}}) : SortList{{}}
    [function{{}}(), total{{}}(), hook{{}}("LIST.element")]
  hooked-symbol Lbl'Unds'List'Unds'{{}}(SortList{{}}, SortList{{}}) : SortList{{}}
    [function{{}}(), total{{}}(), hook{{}}("LIST.concat"), assoc{{}}()]
  symbol arr{{}}(SortList{{}}, SortInt{{}}, SortKItem{{}}) : {array}{{}} [constructor{{}}()]
  hooked-symbol eqk{{}}(SortKItem{{}}, SortKItem{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("KEQUAL.eq")]
  sort SortC{{}} []
  symbol test{{}}(SortKItem{{}}, SortKItem{{}}) : SortC{{}} [constructor{{}}()]
  symbol done{{}}(SortBool{{}}) : SortC{{}} [constructor{{}}()]
  axiom{{}} \rewrites{{SortC{{}}}}(
      \and{{SortC{{}}}}(test{{}}(X:SortKItem{{}}, Y:SortKItem{{}}), \top{{SortC{{}}}}()),
      done{{}}(eqk{{}}(X:SortKItem{{}}, Y:SortKItem{{}}))) [label{{}}("test")]
"#
    ))
}

/// array-value-identity (kk:t764-array-sort, decided `rest`) at `==K`: `makeArray(2, 0)` and
/// `makeArray(2, 0) [ 0 <- 0 ]`, `arr(.List, 2, 0)` and `arr(ListItem(0), 2, 0)`, are one element
/// or two in each interpretation under `rest` (arr's no-confusion instance at that pair is held
/// open, t764 [ruling.kore] (3)), so `==K` at them stays applied. A default-mode run takes `rest`
/// and records it, ending at `done(eqk(A, B))`; a strict run stops at the row. The pair written
/// as an evaluated update writes it, `.List ListItem(0)`, is the same pair. Causes, each a
/// contrast differing in it alone: `arr(ListItem(1), 2, 0)`, a different map, is apart from
/// `arr(.List, 2, 0)` in every reading (`false`, no reading, in both modes), and so is the pair
/// at a result sort not named `SortArray`, whose constructor's no confusion stands at every pair.
/// The matcher and the unifier read the pair the same way (below). Moved: `==K` gave `false`
/// with no record and a strict run went on (representations taken silently; ticket
/// krust-array-value-identity).
#[test]
fn keq_at_the_array_pair_reads_array_value_identity() {
    use k_rust_backend::matching::UndecidedReason;
    const REST: (&str, &str) = ("array-value-identity", "rest");
    let item = |n: &str| format!(r#"inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{n}"))"#);
    let array = |sort: &str, list: &str| {
        format!(
            r#"inj{{{sort}{{}}, SortKItem{{}}}}(arr{{}}({list}, \dv{{SortInt{{}}}}("2"), {}))"#,
            item("0")
        )
    };
    let empty = "Lbl'Stop'List{}()".to_owned();
    let zero = format!("LblListItem{{}}({})", item("0"));
    let one = format!("LblListItem{{}}({})", item("1"));
    let updated = format!("Lbl'Unds'List'Unds'{{}}(Lbl'Stop'List{{}}(), {zero})");
    let rest = (REST.0.to_owned(), REST.1.to_owned());

    let definition = array_pair_text("SortArray");
    for list in [&zero, &updated] {
        let (left, right) = (array("SortArray", &empty), array("SortArray", list));
        let start = format!("test{{}}({left}, {right})");
        let end = format!("done{{}}(eqk{{}}({left}, {right}))");
        let default = read_leaves(&definition, &start, ReadingMode::Default);
        assert!(
            matches!(default.as_slice(), [(term, readings, None)]
                if *term == internal_term(&definition, &end) && readings.contains(&rest)),
            "{default:#?}"
        );
        let strict = read_leaves(&definition, &start, ReadingMode::Strict);
        assert!(
            matches!(strict.as_slice(), [(_, readings, Some(point))]
                if readings.is_empty() && point == REST.0),
            "{strict:#?}"
        );
    }

    // The matcher holds the refutation its decomposition would make back to the end of the
    // match, which asks the point: undecided, recording `rest` in default mode and stopping at
    // the row in strict mode. Against `arr(ListItem(1), 2, 0)` it refutes in both, reading
    // nothing.
    let point = OpenPoint::ARRAY_VALUE_IDENTITY;
    for match_mode in [MatchMode::Rewrite, MatchMode::Evaluate] {
        let at = |mode, right: &str| {
            scoped_match(
                &definition,
                match_mode,
                mode,
                &array("SortArray", &empty),
                &array("SortArray", right),
            )
        };
        let (result, readings, opened) = at(ReadingMode::Default, &zero);
        assert!(
            matches!(result, MatchResult::Undecided(UndecidedReason::ReadingPair(at)) if at == point)
                && readings
                    .iter()
                    .map(|reading| (reading.parameter.to_string(), reading.reading.to_string()))
                    .eq([rest.clone()])
                && opened.is_none(),
            "{match_mode:?} default: {result:?} {readings:?} {opened:?}"
        );
        let (result, readings, opened) = at(ReadingMode::Strict, &zero);
        assert!(
            matches!(result, MatchResult::Undecided(UndecidedReason::ReadingPair(at)) if at == point)
                && readings.is_empty()
                && opened == Some(point.into()),
            "{match_mode:?} strict: {result:?} {readings:?} {opened:?}"
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (result, readings, opened) = at(mode, &one);
            assert!(
                matches!(result, MatchResult::Failed(_)) && readings.is_empty() && opened.is_none(),
                "{match_mode:?} {mode:?} contrast: {result:?} {readings:?} {opened:?}"
            );
        }
    }
    // The unifier keeps the pair's equation for the predicate layer, which reads the point
    // there; it refutes the contrast.
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let unify = |right: &str| {
            let scope = ReadingScope::enter(mode);
            let unified = unify_term_pairs(
                &definition,
                Substitution::default(),
                [(
                    internal_term(&definition, &array("SortArray", &empty)),
                    internal_term(&definition, &array("SortArray", right)),
                )],
            );
            (unified, scope.readings(), scope.opened())
        };
        let (unified, readings, opened) = unify(&zero);
        assert!(
            matches!(unified, UnificationResult::Unified(_))
                && readings.is_empty()
                && opened.is_none(),
            "{mode:?}: {unified:?}"
        );
        let (unified, readings, opened) = unify(&one);
        assert!(
            matches!(unified, UnificationResult::Bottom(_))
                && readings.is_empty()
                && opened.is_none(),
            "{mode:?} contrast: {unified:?}"
        );
    }

    let twin = array_pair_text("SortVec");
    let contrasts = [
        (
            &definition,
            array("SortArray", &empty),
            array("SortArray", &one),
        ),
        (&twin, array("SortVec", &empty), array("SortVec", &zero)),
    ];
    for (definition, left, right) in contrasts {
        let start = format!("test{{}}({left}, {right})");
        let end = internal_term(definition, r#"done{}(\dv{SortBool{}}("false"))"#);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let leaves = read_leaves(definition, &start, mode);
            assert!(
                matches!(leaves.as_slice(), [(term, readings, point)]
                    if *term == end
                        && !readings.iter().any(|(row, _)| row == REST.0)
                        && point.as_deref() != Some(REST.0)),
                "{mode:?} {start}: {leaves:#?}"
            );
        }
    }
}

/// A clean meet-closed overload family for the per-decision controls of
/// [`every_decision_on_a_clean_familys_member_terms_asks_the_overload_row`]: sorts `Int < Exp`,
/// both below `KItem`; the constants `one` of `Int` and `c`, `done` of `Exp`; the constructors
/// `go(Exp)` and `wrap(Exp)` of `Exp`; the members `g` at `Exp` and `p` at `Int`, constructors,
/// with the overload axiom `g(inj(X)) = p(X)` (kk:t407-overload-uncovered [ruling.kore] (2): the
/// family {g, p} is closed under meets, `Int` below `Exp`, so the policy picks `overload-equal`);
/// `K` with `kseq`, `dotk` and `eqK` hooked `KEQUAL.eq`; and the rewrite axioms `rules`. No
/// member's no confusion is written (`load_members_unstated`): only kk:t407 separates a member's
/// terms. `extra` is added as written.
fn clean_family_text(rules: &str, extra: &str) -> BackendDefinition {
    let subsort = |sub: &str, sup: &str| {
        format!(
            r#"
  axiom{{R}} \exists{{R}}(Val:Sort{sup}{{}},
      \equals{{Sort{sup}{{}}, R}}(Val:Sort{sup}{{}}, inj{{Sort{sub}{{}}, Sort{sup}{{}}}}(From:Sort{sub}{{}})))
      [subsort{{Sort{sub}{{}}, Sort{sup}{{}}}}()]"#
        )
    };
    load_members_unstated(&format!(
        r#"
  sort SortInt{{}} []
  sort SortExp{{}} []
  sort SortKItem{{}} []
  sort SortK{{}} []
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  symbol inj{{From, To}}(From) : To [sortInjection{{}}(), injective{{}}()]
  {}
  {}
  {}
  symbol one{{}}() : SortInt{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol done{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol go{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol wrap{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol g{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol p{{}}(SortInt{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \equals{{SortExp{{}}, R}}(
      g{{}}(inj{{SortInt{{}}, SortExp{{}}}}(X:SortInt{{}})),
      p{{}}(X:SortInt{{}})
  ) [symbol-overload{{}}(g{{}}(), p{{}}())]
  symbol kseq{{}}(SortKItem{{}}, SortK{{}}) : SortK{{}} [constructor{{}}(), functional{{}}()]
  symbol dotk{{}}() : SortK{{}} [constructor{{}}(), functional{{}}()]
  hooked-symbol eqK{{}}(SortK{{}}, SortK{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("KEQUAL.eq")]
{rules}
{extra}
"#,
        subsort("Int", "Exp"),
        subsort("Exp", "KItem"),
        subsort("Int", "KItem"),
    ))
}

/// The rewrite axiom `left => right` at sort `Exp`, labelled `label`.
fn exp_rule(label: &str, left: &str, right: &str) -> String {
    format!(
        "  axiom{{}} \\rewrites{{SortExp{{}}}}(\n      \\and{{SortExp{{}}}}({left}, \\top{{SortExp{{}}}}()),\n      \\and{{SortExp{{}}}}({right}, \\top{{SortExp{{}}}}())\n  ) [label{{}}(\"{label}\")]\n"
    )
}

/// The soundness precondition of OVLCLEAN-6 (KCore's ruling of 2026-12-04, (b)): kk:t407-
/// overload-uncovered is consumed per decision. Wherever an outcome turns on a member's term at
/// arguments no more specific production covers being apart from, or equal to, another member's
/// term, a constructor's outside every family, or an injection into the family's sort, the
/// decision asks the row overload-uncovered-arguments, or is not made: a default-mode scope that
/// decides records `overload-equal`, a strict scope never decides there and takes no reading. No
/// site decides silently. Shown at each site on [`clean_family_text`], whose family is clean
/// (`SymbolAttributes::overload_family_clean`):
/// - the matcher, a success: `go(g(E))` against `go(p(one()))` binds `E = inj(one())` through the
///   overload axiom, and that binding is the only one only where `g` at the uncovered arguments
///   (`E` no injection from `Int`) is apart from `p(one())`; the matcher leaves the lifted pair to
///   the unifier, and the run never answers the successor without the reading;
/// - the matcher, failures where the heads differ: `go(p(X))` against `go(g(c()))` (another
///   member at an uncovered argument) and `go(inj(one()))` (an injection into `Exp`);
/// - the unifier, at the same failing pairs (it keeps the clash as a constraint);
/// - `==K` (`KEQUAL.eq`) at `p(one())` against `g(c())` and `inj(one())`, each under `kseq` (it
///   leaves the application);
/// - the rule index: a rule whose left side is rooted at the member `p`, run at a subject rooted
///   at `g` or `inj` (the only rule of its text, so no other rule's failure asks for it), and the
///   same pairs below `go`: never stuck reading nothing, never stepped. A rule left out by the
///   index's head filtering without the row asked would leave the default run stuck reading
///   nothing.
///
/// A negative control only: it shows no silent decision, and no site asking. At `g(c())` on the
/// bare family (main 16cdd73343) the matcher defers, the unifier keeps a constraint, `==K` leaves
/// the application and the run ends `Indeterminate` (no solver), none recording the reading or
/// opening the row; the `inj(one())` and below-`go` cases were not inspected. That differs from
/// the pins on [`overload_family_text`] (stuck recording `overload-equal` with no solver), so
/// whether this family is clean, and ruled, is not established here (its general member `g` is a
/// constructor, theirs `q` an `anywhere` production). The constructor outside every family is not
/// controlled: the loader writes its apartness from the members (`c` left out above).
/// `extra` sentences that make the family no less clean leave every answer as it is.
fn assert_every_site_asks_the_overload_row(extra: &str, case: &str) {
    use k_rust_backend::builtin::{BuiltinResult, evaluate_hook};

    let names_row = |opened: Option<OpenPoints>| {
        opened.is_some_and(|points| {
            points
                .iter()
                .any(|point| point.parameter_name() == "overload-uncovered-arguments")
        })
    };
    let definition = clean_family_text(
        &exp_rule("lift", "go{}(g{}(E:SortExp{}))", "wrap{}(E:SortExp{})"),
        extra,
    );
    let inj = |term: &str| format!("inj{{SortInt{{}}, SortExp{{}}}}({term})");
    // Not `c()`: the loader writes `c`'s no confusion against every constructor of `Exp` that
    // shares no family with it, the members among them, so that pair is apart by a written
    // sentence, in every reading.
    let apart_subjects = ["g{}(c{}())".to_owned(), inj("one{}()")];

    // The matcher, a success. The matcher alone may leave the lifted pair to the unifier
    // (`Indeterminate` with a remainder, deciding nothing and reading nothing); where it answers
    // a success it asks the row. The run, which resolves the remainder, does: its one successor
    // `wrap(inj(one()))` is the only one only under `overload-equal`.
    let pattern = internal_term(&definition, "go{}(g{}(E:SortExp{}))");
    let subject = internal_term(&definition, "go{}(p{}(one{}()))");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let scope = ReadingScope::enter(mode);
        let result = match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject);
        let asked = scope.readings().contains(&OVERLOAD_EQUAL) || names_row(scope.opened());
        assert!(
            match &result {
                MatchResult::Success(_) => mode == ReadingMode::Default && asked,
                MatchResult::Indeterminate { .. } => asked || scope.readings().is_empty(),
                _ => false,
            },
            "{case}: success, {mode:?}: {result:?} {:?} {:?}",
            scope.readings(),
            scope.opened()
        );
    }
    let start = "go{}(p{}(one{}()))";
    let lifted = internal_term(&definition, "wrap{}(inj{SortInt{}, SortExp{}}(one{}()))");
    let leaves = run(&definition, start, ReadingMode::Default);
    assert!(
        leaves.iter().all(|leaf| {
            matches!(leaf.halt_reason, HaltReason::Indeterminate(_))
                || leaf.pattern.term == lifted && leaf.readings().contains(&OVERLOAD_EQUAL)
        }),
        "{case}: success run, Default: {leaves:#?}"
    );
    let leaves = run(&definition, start, ReadingMode::Strict);
    assert!(
        !leaves.iter().any(|leaf| leaf.pattern.term == lifted)
            && leaves.iter().all(|leaf| leaf.readings().is_empty()),
        "{case}: success run, Strict: {leaves:#?}"
    );

    let pattern = internal_term(&definition, "go{}(p{}(X:SortInt{}))");
    for apart in &apart_subjects {
        let subject = internal_term(&definition, &format!("go{{}}({apart})"));
        // The matcher, a failure: it fails the pair only asking the row (a default scope
        // recording `overload-equal`, never a strict one), or leaves it to the unifier, deciding
        // nothing (`Indeterminate` with the pair as its remainder); the run below then decides.
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let result =
                match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject);
            assert!(
                match &result {
                    MatchResult::Failed(_) => {
                        mode == ReadingMode::Default && scope.readings().contains(&OVERLOAD_EQUAL)
                    }
                    MatchResult::Indeterminate { .. } => {
                        mode == ReadingMode::Default || scope.readings().is_empty()
                    }
                    _ => false,
                },
                "{case}: {apart} failure, {mode:?}: {result:?} {:?} {:?}",
                scope.readings(),
                scope.opened()
            );
        }

        // The unifier: it refutes the pair only asking the row, or keeps the clash as a
        // constraint, deciding nothing (whose simplification the run below decides); it never
        // unifies the pair outright.
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let result = unify_term_pairs(
                &definition,
                Substitution::new(),
                [(pattern.clone(), subject.clone())],
            );
            assert!(
                match &result {
                    UnificationResult::Bottom(_) => {
                        mode == ReadingMode::Default && scope.readings().contains(&OVERLOAD_EQUAL)
                    }
                    UnificationResult::Unified(unification) => {
                        !unification.constraints.is_empty()
                            && (mode == ReadingMode::Default || scope.readings().is_empty())
                    }
                    UnificationResult::Unsupported { .. } => {
                        mode == ReadingMode::Default || scope.readings().is_empty()
                    }
                },
                "{case}: {apart} unification, {mode:?}: {result:?} {:?} {:?}",
                scope.readings(),
                scope.opened()
            );
        }

        // `==K`.
        let k = |term: &str| {
            internal_term(
                &definition,
                &format!("kseq{{}}(inj{{SortExp{{}}, SortKItem{{}}}}({term}), dotk{{}}())"),
            )
        };
        let arguments = [k("p{}(one{}())"), k(apart)];
        let falsity = internal_term(&definition, r#"\dv{SortBool{}}("false")"#);
        // It answers `false` only asking the row, or leaves the application, deciding nothing;
        // it never answers `true`.
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let result = evaluate_hook("KEQUAL.eq", &arguments);
            assert!(
                match &result {
                    Ok(Ok(BuiltinResult::Value(value))) => {
                        *value == falsity
                            && mode == ReadingMode::Default
                            && scope.readings().contains(&OVERLOAD_EQUAL)
                    }
                    Ok(Ok(BuiltinResult::NotApplicable)) => {
                        mode == ReadingMode::Default || scope.readings().is_empty()
                    }
                    _ => mode == ReadingMode::Strict && names_row(scope.opened()),
                },
                "{case}: {apart} ==K, {mode:?}: {result:?} {:?} {:?}",
                scope.readings(),
                scope.opened()
            );
        }
    }

    // Runs: the rule index, at a rule rooted at the member `p` (its text's only rule), and the
    // match below `go` (the matcher's deferred failures above, decided).
    let rooted = clean_family_text(&exp_rule("root", "p{}(X:SortInt{})", "done{}()"), extra);
    let below = clean_family_text(
        &exp_rule("below", "go{}(p{}(X:SortInt{}))", "done{}()"),
        extra,
    );
    let runs = apart_subjects
        .iter()
        .map(|apart| (&rooted, apart.clone()))
        .chain(
            apart_subjects
                .iter()
                .map(|apart| (&below, format!("go{{}}({apart})"))),
        );
    for (rooted, apart) in runs {
        let apart = &apart;
        let subject = internal_term(rooted, apart);
        let leaves = run(rooted, apart, ReadingMode::Default);
        // Stuck at the subject only recording the reading, or left undecided (with no solver,
        // the kept clash constraint is `Indeterminate`): never stuck reading nothing, never
        // stepped.
        assert!(
            !leaves.is_empty()
                && leaves.iter().all(|leaf| {
                    leaf.pattern.term == subject
                        && match &leaf.halt_reason {
                            HaltReason::Stuck => leaf.readings().contains(&OVERLOAD_EQUAL),
                            HaltReason::Indeterminate(_) => true,
                            _ => false,
                        }
                }),
            "{case}: {apart} run, Default: {leaves:#?}"
        );
        let leaves = run(rooted, apart, ReadingMode::Strict);
        assert!(
            !leaves.is_empty()
                && leaves.iter().all(|leaf| {
                    leaf.pattern.term == subject
                        && leaf.readings().is_empty()
                        && matches!(
                            leaf.halt_reason,
                            HaltReason::Indeterminate(_) | HaltReason::Simplification(_)
                        )
                }),
            "{case}: {apart} run, Strict: {leaves:#?}"
        );
    }
}

/// [`assert_every_site_asks_the_overload_row`] on the family with no other sentence.
#[test]
fn every_decision_on_a_clean_familys_member_terms_asks_the_overload_row() {
    assert_every_site_asks_the_overload_row("", "bare");
}

/// The declarations the right-side-use controls' equations apply
/// ([`an_opaque_equations_right_side_is_a_use_only_where_no_equation_equates_a_member_term`]):
/// the functions `d()`, `f()`, `e(Exp)` and `k(Exp)` of `SortExp`, injective in no reading, and
/// the hooked function `h(Exp)`.
const USE_HEADS: &str = r#"
  symbol d{}() : SortExp{} [function{}()]
  symbol f{}() : SortExp{} [function{}()]
  symbol e{}(SortExp{}) : SortExp{} [function{}()]
  symbol k{}(SortExp{}) : SortExp{} [function{}()]
  hooked-symbol h{}(SortExp{}) : SortExp{} [function{}(), hook{}("KREFLECTION.id")]
"#;

/// The equation `left = right` at sort `Exp`, `left` a nullary head's application, as kompile
/// writes one with no requires clause (premise `\and(\top, \top)`); its free variables are
/// universally quantified, as every axiom's are.
fn exp_equation(left: &str, right: &str) -> String {
    format!(
        "  axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\top{{R}}()), \\equals{{SortExp{{}}, R}}({left}, \\and{{SortExp{{}}}}({right}, \\top{{SortExp{{}}}}()))) []\n"
    )
}

/// `e`'s equation as kompile writes a function's: its argument the variable `X0`, bound by the
/// premise membership `X0 \in argument`, and `right` under `\and` with `\top`.
fn e_equation(label: &str, argument: &str, right: &str) -> String {
    unary_equation("e", label, argument, right)
}

/// [`e_equation`] at the unary head `head`.
fn unary_equation(head: &str, label: &str, argument: &str, right: &str) -> String {
    format!(
        r#"  axiom{{R}} \implies{{R}}(
      \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortExp{{}}, R}}(X0:SortExp{{}}, {argument}), \top{{R}}())),
      \equals{{SortExp{{}}, R}}({head}{{}}(X0:SortExp{{}}), \and{{SortExp{{}}}}({right}, \top{{SortExp{{}}}}()))
  ) [label{{}}("{label}")]
"#
    )
}

/// KCore's ruling of 2026-12-04 (OVLCLEAN-7): an equation's right side proper is a use, not a
/// claim, only where its head is a declared function injective in no reading and not hooked,
/// every two of the head's equations clash at an argument by apartness the decision already
/// has, each equation's own instances equate no two terms, and the same holds of every head
/// whose right sides reach a member through such heads.
///
/// Each control adds sentences to [`overload_family_text`] closed under meets and runs its
/// pinned subject `go(r(c(), one()))` ([`a_lift_refuted_at_uncovered_arguments_follows_the_family_closure`]).
/// Where the family stays clean (`SymbolAttributes::overload_family_clean`), the default run is
/// stuck at the subject recording `overload-equal`, as with no sentence added, and the strict run
/// stops at its start at overload-uncovered-arguments. Where a sentence makes it unclean, no
/// reading separates `r(c(), one())` from `l(X, E)`: the default run records no
/// `overload-equal` and is not stuck there; the strict run takes no reading either. The member
/// term each control reaches is `l(one(), c())`.
///
/// Unclean, each by its cause:
/// 1. `d() = l(one(), c())`, `d() = c()`: the two equations do not clash (c4956's shape).
/// 2. `f() = go(l(one(), c()))`, `f() = go(c())`: the same below a constructor.
/// 3. `f() = d()`, `f() = c()`, `d() = l(one(), c())`: `d` alone passes, but `f`'s overlapping
///    equations reach the member through `d` (the ruling's closure, (c)).
/// 4. `e(k(X)) = l(one(), X)`, `k` a function: two instances at one argument may disagree on
///    `X` (the ruling's (b)).
/// 5. `\forall X. d() = l(X, c())`: a right-side variable the left side does not bind.
/// 6. `h(X) = l(one(), X)`, `h` hooked: the hook's value is one more equation of `h`.
/// 8. Control 7's text with its second equation at `m(X2, Y2)`: no clash, the cause control 7
///    differs in alone.
/// 10. Control 9's equation beside `e(Z) = l(one(), c())`: no clash, and at `Z = k(X)` the two
///     equate `c()` with the member term.
///
/// Clean:
/// 7. The mkDecls shape, as kompile writes a function's equations: `e(m(X, Y)) = l(X, c())` and
///    `e(c()) = c()`, the two clashing at `m` against `c`, which the fixture's written no
///    confusion (`with_constructor_axioms_outside_families`: F2 of `c` against every
///    constructor of `Exp` outside its family, F3 of every constructor, `m` among them) states
///    apart, the pattern `m(X, Y)` injective by its written F3. The clash and the pattern rest
///    on written sentences. Its premises (`X0 \in m(X, Y)`, `X0 \in c()`) are exempt only
///    because `e`, of at most one value (`function{}()`, kk:t244), is given at most one element
///    by each right side (a8's answer (b) of 2026-12-05, OVLTOP-4d), which at `l(X, c())` and
///    `c()` rests on kk:t400's `one-value` at the constructors: the default run records it too
///    (moved: recorded no `one-value` before; cause OVLTOP-4d (b), right by a8's ruling (ii)). A clash or a
///    pattern that rests on a reading (kk:t407's member distinctness or injectivity, kk:t396's
///    constructors-unless-equated) is not taken: the right side stays a claim, sound and
///    imprecise (a precision ticket).
/// 9. `e(k(X)) = c()`, `e`'s one equation: control 4's argument, `k` a function and so no
///    constructor pattern, but its right side holds no variable, so two instances at one argument
///    give the same `c()` and equate nothing (the ruling's (b) by its purpose; OVLTOP-2-FIX).
///    Any model of the other sentences extends by giving `e` the value `c()` on `k`'s image.
///    (With a member's application `l(Y, c())` as the argument the family is clean too, recording
///    both overload-equal readings, but this fixture's lift is then left to the solver, which is
///    unavailable here; k-rust's direct_answer pins that shape,
///    `a_premise_membership_is_claimed_where_its_variable_is`.)
#[test]
fn an_opaque_equations_right_side_is_a_use_only_where_no_equation_equates_a_member_term() {
    const SUBJECT: &str = "go{}(r{}(c{}(), one{}()))";
    let member = "l{}(one{}(), c{}())";
    let mkdecls = |second: &str| {
        format!(
            "{}{}",
            e_equation(
                "e-m",
                "m{}(X:SortInt{}, Y:SortInt{})",
                "l{}(X:SortInt{}, c{}())"
            ),
            e_equation("e-other", second, "c{}()"),
        )
    };
    let function_argument = e_equation("e-k", "k{}(X:SortExp{})", "c{}()");
    let unclean = [
        (
            "1",
            exp_equation("d{}()", member) + &exp_equation("d{}()", "c{}()"),
        ),
        (
            "2",
            exp_equation("f{}()", &format!("go{{}}({member})"))
                + &exp_equation("f{}()", "go{}(c{}())"),
        ),
        (
            "3",
            exp_equation("f{}()", "d{}()")
                + &exp_equation("f{}()", "c{}()")
                + &exp_equation("d{}()", member),
        ),
        (
            "4",
            e_equation("e-k", "k{}(X:SortExp{})", "l{}(one{}(), X:SortExp{})"),
        ),
        (
            "5",
            // `X` free: the axiom holds at every valuation, `\forall X. d() = l(X, c())`.
            exp_equation("d{}()", "l{}(X:SortInt{}, c{}())"),
        ),
        (
            "6",
            unary_equation("h", "h-any", "X:SortExp{}", "l{}(one{}(), X:SortExp{})"),
        ),
        ("8", mkdecls("m{}(X2:SortInt{}, Y2:SortInt{})")),
        (
            "10",
            function_argument.clone() + &e_equation("e-z", "Z:SortExp{}", member),
        ),
    ];
    let clean = [
        (
            "bare",
            String::new(),
            &[FUNCTIONAL_AXIOM, COVERED_OVERLOAD_EQUAL, OVERLOAD_EQUAL][..],
        ),
        (
            "7",
            mkdecls("c{}()"),
            &[
                ONE_VALUE,
                FUNCTIONAL_AXIOM,
                COVERED_OVERLOAD_EQUAL,
                OVERLOAD_EQUAL,
            ][..],
        ),
    ];
    // Control 9: clean, so the default run takes overload-equal at the subject; past it, with a
    // function applied in a premise membership of the text (`e`'s `X0 \in k(X)`), the lift is
    // left to the solver, unavailable here (observed; with a constructor argument there, as in
    // control 7, the run is stuck). The strict run stops at its start as every clean one does.
    {
        let definition =
            overload_family_text_with(true, &format!("{USE_HEADS}{function_argument}"));
        let subject = internal_term(&definition, SUBJECT);
        let default = run(&definition, SUBJECT, ReadingMode::Default);
        assert!(
            matches!(
                default.as_slice(),
                [leaf] if leaf.pattern.term == subject
                    && matches!(&leaf.halt_reason,
                        HaltReason::Indeterminate(IndeterminateReason::Smt { rule_id, .. })
                            if rule_id == "lift")
                    && leaf.readings().contains(&OVERLOAD_EQUAL)
            ),
            "clean 9, Default: {default:#?}"
        );
        let strict = run(&definition, SUBJECT, ReadingMode::Strict);
        assert!(
            stopped_at_start(&strict, &subject, "overload-uncovered-arguments"),
            "clean 9, Strict: {strict:#?}"
        );
    }
    for (case, extra, readings) in clean {
        let definition = overload_family_text_with(true, &format!("{USE_HEADS}{extra}"));
        let subject = internal_term(&definition, SUBJECT);
        let default = run(&definition, SUBJECT, ReadingMode::Default);
        assert!(
            matches!(
                default.as_slice(),
                [leaf] if leaf.pattern.term == subject
                    && matches!(leaf.halt_reason, HaltReason::Stuck)
                    && leaf.readings() == readings
            ),
            "clean {case}, Default: {default:#?}"
        );
        let strict = run(&definition, SUBJECT, ReadingMode::Strict);
        assert!(
            stopped_at_start(&strict, &subject, "overload-uncovered-arguments"),
            "clean {case}, Strict: {strict:#?}"
        );
    }
    for (case, extra) in unclean {
        let definition = overload_family_text_with(true, &format!("{USE_HEADS}{extra}"));
        let subject = internal_term(&definition, SUBJECT);
        // The default run stops at its start on the row, taking no reading of it: no reading
        // separates an unclean family's terms.
        let default = run(&definition, SUBJECT, ReadingMode::Default);
        assert!(
            matches!(
                default.as_slice(),
                [leaf] if leaf.pattern.term == subject
                    && matches!(&leaf.halt_reason, HaltReason::Simplification(
                        k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. })
                        if points.to_string() == "overload-uncovered-arguments")
                    && !leaf.readings().contains(&OVERLOAD_EQUAL)
            ),
            "unclean {case}, Default: {default:#?}"
        );
        let strict = run(&definition, SUBJECT, ReadingMode::Strict);
        assert!(
            stopped_at_start(&strict, &subject, "overload-uncovered-arguments"),
            "unclean {case}, Strict: {strict:#?}"
        );
    }
}
