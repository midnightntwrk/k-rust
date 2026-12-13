//! Public contracts of `k_rust_backend::rewrite`.

use std::sync::Arc;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fmt::{Debug, Write},
    time::Duration,
};

use k_rust_backend::substitution::substitute;
use k_rust_backend::{
    builtin::{BuiltinEffect, UnsupportedHookReason},
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic},
    fresh::FreshCounter,
    matching::MissingFact,
    rewrite::*,
    rule::{Predicate, RuleOrigin, Theory},
    search::{
        PatternMatch, PatternMatchError, ResultModality, match_disjunction,
        match_disjunction_with_solver,
    },
    simplify::{
        BudgetSubject, DEFAULT_MAX_SIMPLIFICATION_ITERATIONS, SimplificationError,
        SimplificationOptions,
    },
    smt::{NoSolver, Satisfiability, SmtError, SmtSolver, TranslationError, Validity},
    stop::{CancellationToken, Stop, StopCause, Stoppable},
    substitution::Substitution,
    term::{
        HeadRole, Sort, Term, TermKind, Variable,
        names::{VariableProvenance, encode_variable_name},
    },
    timeout::StepTimeoutMode,
    transition::{
        EvaluationClass, ExecutionIoState, ObservationEvent, ObservationFilterError,
        ObservationOptions, PatternDigest, TransitionClass, UncommittedReason,
    },
};
use k_rust_kore::{
    kore::parser::{parse_definition, parse_pattern},
    measure::{Counter, snapshot},
    names::BuiltinSort,
};
use sha2::{Digest, Sha256};

use crate::support::{
    ScriptedQuery, ScriptedSolver, ceil_div_definition, condition_exhausted, first_origin,
    ground_cell_set_definition, ground_overload_definition, internal_term, rule, search_definition,
    unstopped::{rewrite_step, rewrite_step_sequential_with_solver, rewrite_step_with_solver},
    with_constructor_axioms,
};

/// The pins hash a result's `Debug` rendering without the lines of fields added after they were
/// taken and absent from these results (`state_matches: None`, FZ-STATESET-MATCH), so a pin
/// still states the rendering it was taken from and an added absent field moves none of them.
/// A leaf's count of arrivals at a stop (`ExecutionLeaf::stops`) was added later too: these
/// requests set no stop count, so it is 0, or 1 on a cut-point or terminal-rule leaf, which is
/// what its halt already states, and its line is left out alike; so is the leaf's count of all
/// its arrivals (`ExecutionLeaf::arrivals`), which equals it on a run without a stop condition.
/// A result's list of the stop rules a run passed as one of several successors
/// (`ExecutionResult::passed_stops`), its list of short-circuit readings
/// (`short_circuit_readings`), and its probe marks (`marks`) were added later as well.
/// Empty lists are left out, and a listed entry still moves the pin.
/// A term node's stored head shape (`shape` in its attributes) was added later too, and it is
/// present on every node, so no line filter can leave it out. It is a function of the node's
/// kind, which the rendering already shows, so the pins were re-taken with it and still state
/// the results they were taken from. A result's count of polls (`ExecutionResult::polls`) was
/// added later still and is left out, whatever its value: it counts the work, not the result.
/// A rule's numbers (`RuleAttributes::numbers`, one line) were added after that and are left
/// out: they restate the marks its rank was read from.
/// A term node's hookless-literal mark (`hookless_literal` in its attributes, one line) was added
/// after that. Its unmarked line is left out: no term these fixtures build holds a domain value
/// of a sort without a hook, so it is `false` on every node; a marked node still moves the pin.
/// A contradicted `total` record's equation attributes (`ContradictedTotal::attributes`) became
/// `ContradictedTotal::axiom`, `Equation(..)` around the same attributes, when a hook's stated
/// no value became a second way to contradict the claim (`ContradictingAxiom::Hook`). The pins
/// T8, T9, T13 and T16, whose records are all `dead`'s equation, were re-taken with it: their
/// renderings, with that one field mapped back to the old shape, give the old digests.
fn assert_be08_capture(name: &str, value: &impl Debug, expected_sha256: &str) {
    let rendered = format!("{value:#?}");
    // The facts written sentences state of a symbol (`SymbolAttributes::stated_facts`) were
    // added later still and are left out, the whole block: these pins' definitions write no
    // such sentence, so the block holds only what the declarations give (one way at a symbol
    // of no argument).
    let mut stated_block: Option<usize> = None;
    // `SymbolAttributes::class_apart_from_injections`, added later (kk:t401 over a bounded
    // anywhere class, a8 Q3 of 2026-12-03): its unset block (no source, no reading) is left
    // out, all seven lines; no symbol of these pins' definitions heads an anywhere equation, so
    // the block is unset at every symbol. A set block (a source or a reading) still moves the
    // pin.
    const UNSET_CLASS_APARTNESS: [&str; 7] = [
        "class_apart_from_injections: ClassApartness {",
        "sources: {},",
        "readings: ValueReadings {",
        "production_value: false,",
        "functional_axiom: false,",
        "},",
        "},",
    ];
    // `SymbolAttributes::overload_family_clean_rests`, added later (OVLTOP-4d: the readings
    // `overload_family_clean` rests on): its unset block (no reading) is left out, all six lines;
    // these pins' definitions have no overload relation, so no symbol's clean mark rests on a
    // reading. A set block still moves the pin.
    const UNSET_CLEAN_RESTS: [&str; 6] = [
        "overload_family_clean_rests: WrittenSelectedCount {",
        "functional_axiom: false,",
        "one_value: false,",
        "either_at_functional_axiom: false,",
        "either_at_one_value: false,",
        "},",
    ];
    // `ValueReadings::overload_equal`, added later (kk:t407-overload-uncovered's
    // `overload-equal`, a8 Q29 of 2026-12-04): its unset line is left out before the block above
    // is looked for. It is never set on a class, only by a comparison of forms, and these pins'
    // definitions have no overload relation, so it is false wherever it is rendered; a set line
    // still moves the pin.
    // `SymbolAttributes::overload_family_clean`, added later (OVLCLEAN, a8's criterion of
    // 2026-12-04): its unset line is left out too. It is set only on a member of an overload
    // family, and these pins' definitions have no overload relation, so it is false at every
    // symbol; a set line still moves the pin.
    let lines = rendered
        .lines()
        .filter(|line| {
            !matches!(
                line.trim(),
                "overload_equal: false," | "overload_family_clean: false,"
            )
        })
        .collect::<Vec<_>>();
    let mut kept = Vec::with_capacity(lines.len());
    let mut index = 0;
    while index < lines.len() {
        let unset_block = |expected: &[&str]| {
            lines
                .get(index..index + expected.len())
                .is_some_and(|block| {
                    block
                        .iter()
                        .zip(expected)
                        .all(|(line, expected)| line.trim() == *expected)
                })
        };
        if unset_block(&UNSET_CLASS_APARTNESS) {
            index += UNSET_CLASS_APARTNESS.len();
        } else if unset_block(&UNSET_CLEAN_RESTS) {
            index += UNSET_CLEAN_RESTS.len();
        } else {
            kept.push(lines[index]);
            index += 1;
        }
    }
    let rendered = kept
        .into_iter()
        .filter(|line| {
            let indent = line.len() - line.trim_start().len();
            if let Some(opened) = stated_block {
                if indent == opened && line.trim() == "}," {
                    stated_block = None;
                }
                return false;
            }
            if line.trim() == "stated: StatedSymbolFacts {" {
                stated_block = Some(indent);
                return false;
            }
            true
        })
        .filter(|line| {
            !line.trim().starts_with("polls: ")
                && !line.trim().starts_with("numbers: RuleNumbers {")
                && !matches!(
                    line.trim(),
                    "hookless_literal: false,"
                        | "state_matches: None,"
                        | "extra_state_matches: [],"
                        | "stops: 0,"
                        | "stops: 1,"
                        | "arrivals: 0,"
                        | "arrivals: 1,"
                        | "passed_stops: [],"
                        | "short_circuit_readings: [],"
                        | "marks: [],"
                        // `SymbolAttributes::cell_collection_instance`, added later: these pins'
                        // definitions have no cell collection, so it is false at every symbol.
                        | "cell_collection_instance: false,"
                        // `SymbolAttributes::overload_family`, added later: these pins'
                        // definitions have no overload relation, so it is None at every symbol.
                        | "overload_family: None,"
                        // `SymbolAttributes::overload_family_id`, added later: None wherever
                        // `overload_family` is.
                        | "overload_family_id: None,"
                        // `SymbolAttributes::overload_steps`, added later: `All` outside the
                        // overload relation, as at every symbol of these pins.
                        | "overload_steps: All,"
                        // `SymbolAttributes::apart_from_injections`, added later
                        // (kk:t401-inj-ctor-distinct's convention): its empty line is left out;
                        // a symbol of these pins in the convention's scope would show its source
                        // sorts and move the pin.
                        | "apart_from_injections: {},"
                        // `RemainderBranch::written`, added later: the record of what a step
                        // knew of a match it left undecided, which no pinned remainder holds.
                        | "written: [],"
                        // `SymbolAttributes::functional_axiom_alone` and
                        // `ComputedRuleAttributes::discharge_rests_on_functional_axiom`, added
                        // later, and `TermAttributes`' `rigidity_reading`, added with them: no
                        // symbol of these pins' definitions has its one value from
                        // `functional{}()` alone, so all three are false everywhere.
                        | "functional_axiom_alone: false,"
                        | "discharge_rests_on_functional_axiom: false,"
                        | "rigidity_reading: false,"
                        // `SymbolAttributes::functional_constructor`, added later. Its unset
                        // line is left out; the pins T1, T2, T7 and T15, whose definition
                        // (`symbolic_remainder_definition`) declares its constructors
                        // `functional{}()`, were re-taken with it set, their results unchanged.
                        | "functional_constructor: false,"
                        // `SymbolAttributes::injective_unequated`, added later (kk:t493's
                        // `injectivity-unless-equated`). Its unset line is left out; the pins T1,
                        // T2, T7, T8, T9, T12, T13, T15 and T16, whose definitions declare
                        // `injective{}()` constructors and sort injections no equation heads, were
                        // re-taken with it set, their results unchanged (checked with the set line
                        // left out too): a free constructor's one way is kk:t396's and an
                        // injection's its own, not the attribute's, so nothing reads it there.
                        | "injective_unequated: false,"
                        // `SymbolAttributes::constructor_equated`, added later (kk:t396's
                        // `constructors-unless-equated`). Its unset line is left out: no
                        // constructor of these pins' definitions heads an equation.
                        | "constructor_equated: false,"
                        // `SymbolAttributes::equated_with_variable`, added later (kk:t396 (4)'s
                        // variable side). Its unset line is left out: no constructor of these
                        // pins' definitions stands against a variable in an equation.
                        | "equated_with_variable: false,"
                        // `SymbolAttributes::unit_law`, added later (kk:t396 (11) at kk:t100's
                        // unit law). Its unset line is left out: no constructor of these pins'
                        // definitions carries `unit{}()`.
                        | "unit_law: false,"
                        // `TermAttributes`' `reading_float`, added later: whether a term holds
                        // a Float domain value whose identity rests on a reading (a zero token or
                        // an above-range literal); these pins' definitions have no Float value.
                        | "reading_float: false,"
                        // `SymbolAttributes::parted_constant_keywords`, added later (kk:t790's
                        // `by-id`): the keywords a BYTES constant's two marks part on. Its unset
                        // line is left out: these pins' definitions declare no BYTES constant.
                        | "parted_constant_keywords: None,"
                        // `RuleAttributes::frontend_readings`, added later
                        // (`hookless-token-beyond-regex`): the readings an axiom's KORE lists.
                        // Its empty line is left out: no axiom of these pins' definitions lists
                        // one.
                        | "frontend_readings: [],"
                        // `SymbolAttributes::t400_selected` and `t400_functional`, added later
                        // (kk:t400's reader's test): their unset lines are left out, so a pin
                        // whose symbols the test selects none of keeps its digest. The pins T1,
                        // T2, T7 and T15, whose constructors the test selects, were re-taken with
                        // them set; nothing else moved (the step asks no successor count, ruling
                        // a8, so no t400 reading is on their branches or leaves).
                        | "t400_selected: false,"
                        | "t400_functional: false,"
                        // `SymbolAttributes::one_element_by_unit_law`, added later (the unit
                        // of a unit law at a symbol t400's test selects). Its unset line is
                        // left out: no symbol of these pins' definitions carries `unit{}(..)`
                        // unhooked; a set line still moves the pin.
                        | "one_element_by_unit_law: false,"
                        // `SymbolAttributes::anywhere_equated`, added later (kk:t818's
                        // `kore-anywhere-apart`): the symbol heads an equation that carries the
                        // axiom attribute `anywhere{}()`, none with a requires clause. Its unset
                        // line is left out: no axiom of these pins' definitions carries
                        // `anywhere{}()`; a set line still moves the pin.
                        | "anywhere_equated: false,"
                        // `SymbolAttributes::anywhere_roots`, added later (kk:t818 (7): the
                        // class of roots the anywhere equations relate a symbol's terms to). Its
                        // unset line is left out: no axiom of these pins' definitions carries
                        // `anywhere{}()`, so every symbol is `Unrelated`; a set line still moves
                        // the pin.
                        | "anywhere_roots: Unrelated,"
                        // `SymbolAttributes::written_function`, added later (kk:t818's scope
                        // keyed on the written `function{}()`): no symbol of these pins'
                        // definitions writes `value-production{}()`, so it restates
                        // `declared_function`, which the rendering shows, and both lines are
                        // left out.
                        | "written_function: false,"
                        | "written_function: true,"
                        // The `open` of `HaltReason::Branch`, `CutPointRule`, `TerminalRule` and
                        // `DepthBound`, added later (T400-END, ruling a8, 2026-12-02: those leaves
                        // are ends, asking the count their path owes, a strict run's point
                        // carried on the leaf). Its unset line is left out: the pinned leaves of
                        // T2, T15 (Branch, at depth 0) and T16 (CutPointRule, TerminalRule) owe
                        // no count or record its reading, so they carry no point, and their
                        // digests are the ones taken before the field.
                        | "open: None,"
                        // `SymbolAttributes::array_constructor`, added later (T764: Array's
                        // constructor, marked by its declaration, holds t764's pair open): no
                        // symbol of these pins' definitions is Array's constructor, so its unset
                        // line is left out and the digests are the ones taken before the field.
                        | "array_constructor: false,"
                        // `SymbolAttributes::total_with_function`, added later (NOMODELIDS: a
                        // contradicted one value names the facts that state it). It is read from
                        // the declared `function{}()` and `total{}()`, which the rendering shows,
                        // so it restates them: both lines are left out and the digests are the
                        // ones taken before the field. `ContradictedTotal::one_value`, added with
                        // it, is new information, not a restatement: the pins T8, T9, T13 and
                        // T16, whose results hold contradicted `total{}()` claims, were re-taken
                        // once with it (each block `total_attribute: true`); with those blocks
                        // left out each rendering hashes to the digest taken before the field,
                        // so nothing else moved. `ContradictedTotal::source`, added later
                        // (NOMODELIDS-2: what gives the application no value, which names
                        // kk:t190 only for a refuted `ensures`), is information too: the same
                        // pins were re-taken once with it (each `source: EmptyRightSide`, `dead`'s
                        // `\bottom` right side); with its line left out each rendering hashed to
                        // the digest taken before it.
                        | "total_with_function: false,"
                        | "total_with_function: true,"
                )
        })
        .collect::<Vec<_>>()
        .join("\n");
    // The rendering holds each term's `hash`, which hashes a domain value's `KoreString`. That
    // hash takes in the wide mark (`KoreString::is_wide`, bytesdv), so every pin whose capture
    // holds a domain value (T1, T2, T7, T8, T9, T12 to T16) was re-taken once with it: nothing
    // else of those captures moved (the pins hold with the mark left out of the hash).
    let mut actual = String::with_capacity(64);
    for byte in Sha256::digest(rendered.as_bytes()) {
        write!(actual, "{byte:02x}").unwrap();
    }
    if std::env::var_os("KRUST_BE08_CAPTURE").is_some() {
        eprintln!("BE08 capture {name}: sha256={actual}\n{rendered}");
    } else {
        assert_eq!(actual, expected_sha256, "BE08 capture {name}:\n{rendered}");
    }
}

#[derive(Clone, Debug)]
struct FixedSolver {
    satisfiability: Result<Satisfiability, SmtError>,
    validity: Result<Validity, SmtError>,
}

impl SmtSolver for FixedSolver {
    fn is_sat(
        &self,
        _predicates: &[Predicate],
        _substitution: &Substitution,
    ) -> Stoppable<Result<Satisfiability, SmtError>> {
        Ok(self.satisfiability.clone())
    }

    fn check_predicates(
        &self,
        _known: &[Predicate],
        _substitution: &Substitution,
        _checked: &[Predicate],
    ) -> Stoppable<Result<Validity, SmtError>> {
        Ok(self.validity.clone())
    }
}

/// `SortS` carries a hook the backend does not know (`BOX.Box`): the tests read its literals of
/// different texts as different values and each as one element, which a hookless sort's literals
/// are only under a reading of kk:t440-hookless-token-dv. They are generic tokens, not strings, so
/// no `STRING` hook applies to them and the solver sees each as an opaque constant. The text
/// states kompile's no-confusion and injectivity sentences for `wrap` and `done`
/// (`support::with_constructor_axioms`), so they are apart and decompose by written sentences,
/// not by kk:t396-ctor-attribute-alone.
fn definition(axioms: &str) -> BackendDefinition {
    let source = format!(
        r#"[]
            module MAIN
                hooked-sort SortS{{}} [hook{{}}("BOX.Box"), hasDomainValues{{}}()]
                sort SortC{{}} []
                symbol wrap{{}}(SortS{{}}) : SortC{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol done{{}}(SortS{{}}) : SortC{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol link{{}}(SortS{{}}) : SortS{{}}
                    [function{{}}(), total{{}}(), injective{{}}(), no-evaluators{{}}()]
                symbol injectiveFunction{{}}(SortS{{}}) : SortS{{}}
                    [function{{}}(), total{{}}(), injective{{}}()]
                {axioms}
            endmodule []"#
    );
    let syntax =
        with_constructor_axioms(parse_definition(&source).expect("definition should parse"));
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

#[test]
fn bare_variable_can_narrow_to_a_constructor_rule() {
    let source = r#"[]
        module MAIN
            sort SortS{} []
            symbol state{}() : SortS{} [constructor{}(), total{}()]
            symbol done{}() : SortS{} [constructor{}(), total{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(state{}(), \top{SortS{}}()),
                done{}()
            ) [label{}("advance")]
        endmodule []"#;
    let syntax = parse_definition(source).expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let subject = Pattern {
        term: internal_term(&definition, "C:SortS{}"),
        constraints: Vec::new(),
    };
    assert!(matches!(
        rewrite_step_with_solver(
            &definition,
            &subject,
            &mut FreshCounter::default(),
            &NoSolver
        ),
        RewriteResult::Indeterminate { .. }
    ));
    let execution = execute_with_solver(
        &definition,
        subject.clone(),
        ExecutionOptions::default(),
        &NoSolver,
    );
    assert!(matches!(
        execution.leaves.as_slice(),
        [ExecutionLeaf {
            halt_reason: HaltReason::Indeterminate(_),
            ..
        }]
    ));

    #[cfg(feature = "z3")]
    {
        let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
        let result =
            rewrite_step_with_solver(&definition, &subject, &mut FreshCounter::default(), &solver);
        assert!(
            matches!(result, RewriteResult::Branch { .. }),
            "the constructor instance should branch: {result:?}"
        );
    }
}

fn console_io_definition(axioms: &str) -> BackendDefinition {
    let source = format!(
        r#"[]
            module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                sort SortIOError{{}} []
                sort SortIOInt{{}} []
                sort SortIOString{{}} []
                sort SortK{{}} []
                symbol inj{{From, To}}(From) : To [sortInjection{{}}(), injective{{}}()]
                symbol dotk{{}}() : SortK{{}} [constructor{{}}(), total{{}}()]
                symbol Lbl'Hash'EOF{{}}() : SortIOError{{}} [constructor{{}}(), total{{}}()]
                symbol initial{{}}() : SortK{{}} [constructor{{}}(), total{{}}()]
                symbol pending{{}}(SortK{{}}) : SortK{{}} [constructor{{}}(), total{{}}()]
                symbol pair{{}}(SortK{{}}, SortK{{}}) : SortK{{}} [constructor{{}}(), total{{}}()]
                symbol intPair{{}}(SortIOInt{{}}, SortIOInt{{}}) : SortK{{}} [constructor{{}}(), total{{}}()]
                symbol keepInt{{}}(SortIOInt{{}}) : SortK{{}} [constructor{{}}(), total{{}}()]
                symbol keepString{{}}(SortIOString{{}}) : SortK{{}} [constructor{{}}(), total{{}}()]
                symbol dead{{}}(SortK{{}}) : SortK{{}} [function{{}}(), total{{}}()]
                symbol deadInt{{}}(SortIOInt{{}}) : SortK{{}} [function{{}}(), total{{}}()]
                hooked-symbol getc{{}}(SortInt{{}}) : SortIOInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("IO.getc")]
                hooked-symbol read{{}}(SortInt{{}}, SortInt{{}}) : SortIOString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("IO.read")]
                hooked-symbol putc{{}}(SortInt{{}}, SortInt{{}}) : SortK{{}}
                    [function{{}}(), total{{}}(), hook{{}}("IO.putc")]
                hooked-symbol write{{}}(SortInt{{}}, SortString{{}}) : SortK{{}}
                    [function{{}}(), total{{}}(), hook{{}}("IO.write")]
                {axioms}
            endmodule []"#
    );
    let syntax = parse_definition(&source).expect("console definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("console definition should internalize")
}

fn console_pattern(definition: &BackendDefinition, pattern: &str) -> Pattern {
    definition
        .admit_unverified(&parse_pattern(pattern).expect("pattern should parse"), &[])
        .internalize_pattern()
        .expect("pattern should internalize")
}

#[test]
fn direct_rewrite_rejects_a_nested_surviving_macro_without_recovery() {
    let source = r#"[]
        module MAIN
            sort SortS{} []
            symbol state{}(SortS{}) : SortS{} [constructor{}(), total{}()]
            symbol c{}(SortS{}) : SortS{} [constructor{}(), total{}()]
            symbol a{}() : SortS{} [constructor{}(), total{}()]
            symbol done{}() : SortS{} [constructor{}(), total{}()]
            symbol m{}(SortS{}) : SortS{}
                [functional{}(), injective{}(), macro{}(), no-evaluators{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(state{}(c{}(X:SortS{})), \top{SortS{}}()),
                done{}()
            ) [label{}("execute")]
        endmodule []"#;
    let syntax = parse_definition(source).expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let subject = Pattern {
        term: internal_term(&definition, "state{}(m{}(a{}()))"),
        constraints: Vec::new(),
    };
    let before = snapshot();
    let mut fresh = FreshCounter::default();

    let result = rewrite_step(&definition, &subject, &mut fresh);
    let delta = snapshot().delta(&before);

    assert_eq!(
        result,
        RewriteResult::Indeterminate {
            pattern: subject.clone(),
            reason: IndeterminateReason::SurvivingMacroOrAlias { symbol: "m".into() },
        }
    );
    assert_eq!(fresh.next_index(), 0);
    assert_eq!(delta.get(Counter::RewriteIndeterminateRecoveries), 0);
    assert_eq!(delta.get(Counter::MatchingPairs), 0);

    let before = snapshot();
    let execution = execute(
        &definition,
        subject,
        ExecutionOptions {
            max_depth: 0,
            ..ExecutionOptions::default()
        },
    );
    let delta = snapshot().delta(&before);
    let [leaf] = execution.leaves.as_slice() else {
        panic!("expected one invalid-input leaf: {execution:?}");
    };
    assert_eq!(
        leaf.halt_reason,
        HaltReason::Indeterminate(IndeterminateReason::SurvivingMacroOrAlias {
            symbol: "m".into(),
        })
    );
    assert_eq!(leaf.depth, 0);
    assert_eq!(delta.get(Counter::SimplifyRounds), 0);
    assert_eq!(delta.get(Counter::RewriteIndeterminateRecoveries), 0);
    assert_eq!(delta.get(Counter::MatchingPairs), 0);

    let constrained = Pattern {
        term: internal_term(&definition, "state{}(a{}())"),
        constraints: vec![Predicate::Equals(
            internal_term(&definition, "m{}(a{}())"),
            internal_term(&definition, "a{}()"),
        )],
    };
    let before = snapshot();
    let rewrite = rewrite_step(&definition, &constrained, &mut FreshCounter::default());
    assert!(matches!(
        rewrite,
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::SurvivingMacroOrAlias { ref symbol },
            ..
        } if symbol.as_ref() == "m"
    ));
    let execution = execute(
        &definition,
        constrained.clone(),
        ExecutionOptions {
            max_depth: 0,
            max_breadth: Some(0),
            ..ExecutionOptions::default()
        },
    );
    assert!(matches!(
        execution.leaves.as_slice(),
        [ExecutionLeaf {
            halt_reason: HaltReason::Indeterminate(
                IndeterminateReason::SurvivingMacroOrAlias { symbol }
            ),
            ..
        }] if symbol.as_ref() == "m"
    ));
    let state_search = k_rust_backend::search::search_graph(
        &definition,
        constrained.clone(),
        k_rust_backend::search::SearchOptions {
            max_breadth: Some(0),
            ..k_rust_backend::search::SearchOptions::default()
        },
    );
    assert!(matches!(
        state_search.incomplete.as_slice(),
        [k_rust_backend::search::IncompleteSearch::Indeterminate {
            reason: IndeterminateReason::SurvivingMacroOrAlias { symbol },
            ..
        }] if symbol.as_ref() == "m"
    ));
    // Validation empties the frontier, so a zero breadth bound has nothing to exceed.
    assert!(matches!(
        state_search.end,
        k_rust_backend::search::SearchEnd::Exhausted(_)
    ));
    let path_search = k_rust_backend::search::search_paths(
        &definition,
        constrained,
        k_rust_backend::search::SearchOptions {
            max_results: Some(0),
            ..k_rust_backend::search::SearchOptions::default()
        },
    );
    assert!(matches!(
        path_search.incomplete.as_slice(),
        [k_rust_backend::search::IncompleteSearch::Indeterminate {
            reason: IndeterminateReason::SurvivingMacroOrAlias { symbol },
            ..
        }] if symbol.as_ref() == "m"
    ));
    // Validation empties the frontier, so a zero result bound leaves no work behind.
    assert!(matches!(
        path_search.end,
        k_rust_backend::search::SearchEnd::Exhausted(_)
    ));
    let delta = snapshot().delta(&before);
    assert_eq!(delta.get(Counter::SimplifyRounds), 0);
    assert_eq!(delta.get(Counter::RewriteIndeterminateRecoveries), 0);
    assert_eq!(delta.get(Counter::MatchingPairs), 0);
}

#[test]
fn spawning_a_distinct_normalized_ground_cell_has_no_residual_inequality() {
    // The cells' values rest on `f`'s and `g`'s `functional{}()` alone: a step outside a run
    // withholds them (krust-load-claims-carry-readings); a default run keeps the claim and
    // records `functional-axiom`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = ground_cell_set_definition();
    let value = r#"\dv{SortValue{}}("a")"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!("spawnDistinct{{}}(setItem{{}}(cell{{}}(f{{}}({value}))))"),
        ),
        constraints: Vec::new(),
    };

    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let result =
        rewrite_step_with_solver(&definition, &subject, &mut FreshCounter::default(), &solver);
    let RewriteResult::Finished(applied) = result else {
        panic!("the rule must produce a successor rather than a trivial result: {result:?}");
    };
    assert_eq!(applied.unique_id, "spawn-distinct");
    assert_eq!(
        applied.pattern.term,
        internal_term(
            &definition,
            &format!(
                "spawnDistinct{{}}(setConcat{{}}(setItem{{}}(cell{{}}(f{{}}({value}))), setItem{{}}(cell{{}}(g{{}}({value})))))"
            ),
        ),
    );
    assert!(applied.pattern.constraints.is_empty());
}

/// `SortCellSet` is hooked `SET.Set` with its element declared at `SortCell`, a plain sort: it is
/// neither the library's Set (t405 (2): an element at `KItem`) nor a cell collection's sort
/// (t405 (5): its `cell` is a plain constructor, not a `cell{}()` symbol). K's text does not
/// state `SET.concat` there (kk:t207-hook-result-sort (7)), so whether `SetItem(C) SetItem(C)`
/// has no value or is `SetItem(C)` is open, and the step that builds it stops, naming the entry.
#[test]
fn spawning_a_duplicate_ground_cell_reaches_an_open_point() {
    // The cell's value, which makes `SetItem(C) SetItem(C)` a repeated element, rests on `f`'s
    // `functional{}()` alone. A step outside every run withholds it, so it cannot tell the two
    // elements one and stops at an undecided match of `f(X)` against the cell's value, leaving
    // `X` unbound (krust-load-claims-carry-readings); a default
    // run takes `functional-axiom` and then hook-at-declared-sort's default `hook-carries`
    // (Trivial); a strict step stops at the attribute
    // (`a_duplicate_ground_cell_stops_strict_at_the_functional_attribute`).
    let definition = ground_cell_set_definition();
    let value = r#"\dv{SortValue{}}("a")"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!("spawnDuplicate{{}}(setItem{{}}(cell{{}}(f{{}}({value}))))"),
        ),
        constraints: Vec::new(),
    };

    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let result =
        rewrite_step_with_solver(&definition, &subject, &mut FreshCounter::default(), &solver);
    assert!(
        matches!(
            &result,
            RewriteResult::Indeterminate {
                pattern,
                reason,
            } if pattern == &subject
                && unbound_by_undecided_match(reason, "spawn-duplicate")
                    .is_some_and(|unbound| unbound.len() == 1)
        ),
        "outside a run the duplicate set rule stops at an undecided match: {result:#?}"
    );
}

/// The spawning rule of `ground_cell_set_definition` over its hooked value sort, beside a total
/// function `h` into that sort declared with `h_attributes`.
fn value_sort_beside_h_definition(h_attributes: &str) -> BackendDefinition {
    let source = format!(
        r#"[]
            module MAIN
                hooked-sort SortValue{{}} [hook{{}}("BOX.Box"), hasDomainValues{{}}()]
                sort SortCell{{}} []
                hooked-sort SortCellSet{{}}
                    [hook{{}}("SET.Set"), unit{{}}(setUnit{{}}()), element{{}}(setItem{{}}()), concat{{}}(setConcat{{}}())]
                sort SortState{{}} []
                symbol f{{}}(SortValue{{}}) : SortValue{{}}
                    [anywhere{{}}(), functional{{}}(), injective{{}}(), no-evaluators{{}}()]
                symbol g{{}}(SortValue{{}}) : SortValue{{}}
                    [anywhere{{}}(), functional{{}}(), injective{{}}(), no-evaluators{{}}()]
                symbol h{{}}(SortValue{{}}) : SortValue{{}} [{h_attributes}]
                symbol cell{{}}(SortValue{{}}) : SortCell{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                hooked-symbol setUnit{{}}() : SortCellSet{{}}
                    [function{{}}(), total{{}}(), hook{{}}("SET.unit")]
                hooked-symbol setItem{{}}(SortCell{{}}) : SortCellSet{{}}
                    [function{{}}(), total{{}}(), hook{{}}("SET.element")]
                hooked-symbol setConcat{{}}(SortCellSet{{}}, SortCellSet{{}}) : SortCellSet{{}}
                    [function{{}}(), hook{{}}("SET.concat"), assoc{{}}(), comm{{}}(), idem{{}}()]
                symbol spawnDistinct{{}}(SortCellSet{{}}) : SortState{{}} [constructor{{}}()]
                axiom{{}} \rewrites{{SortState{{}}}}(
                    \and{{SortState{{}}}}(
                        spawnDistinct{{}}(setItem{{}}(cell{{}}(f{{}}(X:SortValue{{}})))),
                        \top{{SortState{{}}}}()
                    ),
                    spawnDistinct{{}}(
                        setConcat{{}}(
                            setItem{{}}(cell{{}}(f{{}}(X:SortValue{{}}))),
                            setItem{{}}(cell{{}}(g{{}}(X:SortValue{{}})))
                        )
                    )
                ) [label{{}}("spawn-distinct")]
            endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// `X = "a"` matches `f(X)` to `f("a")` as written, but a step must take every match, and `f(b)`
/// is another one wherever it denotes the value `f("a")` does. Only a claim that `f`'s
/// applications are distinct normal forms rules that out (the backend does not read `injective`
/// on an `anywhere` symbol). A total `h` into the hooked sort that holds `f`'s and `g`'s
/// applications would withdraw that claim at load only if no model could collapse it. Declared
/// `injective` beside `function`, it states one value per application and nothing more
/// (kk:t493 unique-output), which its totality already gives, so a model may collapse it like
/// any other total function: it pins nothing, the claim stands, and the step spawns the cell,
/// exactly as with `h` not injective. This holds before the hookless-literal reading too: the
/// sort is hooked.
#[test]
fn spawning_beside_a_total_injective_function_into_the_value_sort_keeps_the_claim() {
    // As in `spawning_a_distinct_normalized_ground_cell_has_no_residual_inequality`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let subject_text = r#"spawnDistinct{}(setItem{}(cell{}(f{}(\dv{SortValue{}}("a")))))"#;
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let step = |definition: &BackendDefinition| {
        let subject = Pattern {
            term: internal_term(definition, subject_text),
            constraints: Vec::new(),
        };
        rewrite_step_with_solver(definition, &subject, &mut FreshCounter::default(), &solver)
    };

    for h_attributes in [
        "function{}(), functional{}(), injective{}(), no-evaluators{}()",
        "function{}(), functional{}(), no-evaluators{}()",
    ] {
        let definition = value_sort_beside_h_definition(h_attributes);
        let claims = definition.value_claims();
        assert!(
            claims.violations().is_empty(),
            "{h_attributes}: {:?}",
            claims.violations()
        );
        assert!(
            claims.tainted_symbols().is_empty(),
            "{h_attributes}: {:?}",
            claims.tainted_symbols()
        );
        let result = step(&definition);
        let RewriteResult::Finished(applied) = result else {
            panic!("{h_attributes}: with the claim the rule spawns the cell: {result:#?}");
        };
        assert_eq!(applied.unique_id, "spawn-distinct", "{h_attributes}");
        assert!(applied.pattern.constraints.is_empty(), "{h_attributes}");
    }
}

/// The step of [`spawning_a_duplicate_ground_cell_reaches_an_open_point`] in strict mode.
#[test]
fn a_duplicate_ground_cell_stops_strict_at_the_functional_attribute() {
    use k_rust_backend::open_point::{OpenPoint, ReadingMode, ReadingScope};
    let definition = ground_cell_set_definition();
    let value = r#"\dv{SortValue{}}("a")"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!("spawnDuplicate{{}}(setItem{{}}(cell{{}}(f{{}}({value}))))"),
        ),
        constraints: Vec::new(),
    };
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    // The cell's value, which makes it a repeated element, rests on `f`'s `functional{}()`
    // alone (kk:t397): the strict step stops there first, before hook-at-declared-sort.
    let _scope = ReadingScope::enter(ReadingMode::Strict);
    let result =
        rewrite_step_with_solver(&definition, &subject, &mut FreshCounter::default(), &solver);
    assert!(
        matches!(
            &result,
            RewriteResult::Indeterminate {
                reason: IndeterminateReason::OpenPoint { points, .. },
                ..
            } if *points == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
        ),
        "{result:#?}"
    );
}

#[test]
fn ground_non_result_overload_heats_without_a_remainder_branch() {
    // The ground condition's answer rests on a head declared `functional{}()` alone: a step
    // outside a run withholds it (krust-load-claims-carry-readings); a default run takes
    // `functional-axiom` and records it.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = ground_overload_definition();
    let subject = Pattern {
        term: internal_term(
            &definition,
            "state{}(exps{}(fun{}(), inj{SortVals{}, SortExps{}}(dotVals{}())))",
        ),
        constraints: Vec::new(),
    };

    // That `exps(fun(), .Vals)` is no `KResult` is its distinctness at arguments no lesser
    // production covers (overload-uncovered-arguments, a family closed under meets), which a
    // run takes: the step runs in a default-mode scope, as a run's step does
    // (`rewrite_step` opens none of its own).
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    let result = rewrite_step(&definition, &subject, &mut FreshCounter::default());
    let RewriteResult::Finished(applied) = result else {
        panic!("the ground heating condition must be decided: {result:?}");
    };
    assert!(
        scope
            .readings()
            .contains(&k_rust_backend::open_point::ParameterReading {
                parameter: "overload-uncovered-arguments",
                reading: "overload-equal",
            }),
        "{:?}",
        scope.readings()
    );
    assert_eq!(applied.unique_id, "heat-non-result");
    assert_eq!(
        applied.pattern.term,
        internal_term(&definition, "heated{}()")
    );
    assert!(applied.pattern.constraints.is_empty());
}

#[test]
fn list_update_patterns_rewrite_only_when_the_selected_element_agrees() {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortKItem{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortInt{}, SortKItem{}}(V:SortInt{})
                )) [subsort{SortInt{}, SortKItem{}}()]
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
                sort SortState{} []
                hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol listItem{}(SortKItem{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), hook{}("LIST.concat"), assoc{}()]
                hooked-symbol update{}(SortList{}, SortInt{}, SortKItem{}) : SortList{}
                    [function{}(), hook{}("LIST.update")]
                symbol state{}(SortInt{}, SortInt{}, SortList{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        state{}(I:SortInt{}, V:SortInt{}, update{}(L:SortList{}, I:SortInt{}, inj{SortInt{}, SortKItem{}}(V:SortInt{}))),
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("list-update-pattern")]
            endmodule []"#,
        ).unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    // The library List (its element declared at `KItem`), its elements injected: at a List sort
    // of the text's own an item's value would rest on the reading `hook-carries` of
    // hook-at-declared-sort (kk:t207-hook-result-sort (6), (7)), which list-off-range is not
    // about.
    let list = r#"listConcat{}(listItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0"))), listConcat{}(listItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), listItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")))))"#;

    // The update is a pattern, not a mutation: the three agreeing values match. A different
    // value or an invalid index is the update of no base list at one of its indices, and an
    // update outside the indices of its base list is the open point list-off-range
    // (kk:t356-list-off-range): a default-mode run takes the default `no-value` there, in
    // either evaluation mode, records it, and leaves the original state stuck. Under another
    // reading the update of a shorter base list may be the subject, so a strict run stops at
    // the step, the `open(list-off-range)` halt, and work that holds in every reading neither
    // refutes nor takes the match.
    for (index, value, applies) in [
        (0, 0, true),
        (1, 1, true),
        (2, 2, true),
        (0, 1, false),
        (-1, 2, false),
        (3, 3, false),
    ] {
        let subject = Pattern {
            term: internal_term(
                &definition,
                &format!(
                    r#"state{{}}(\dv{{SortInt{{}}}}("{index}"), \dv{{SortInt{{}}}}("{value}"), {list})"#
                ),
            ),
            constraints: Vec::new(),
        };
        let result = |evaluation| {
            k_rust_backend::evaluation::with_evaluation(evaluation, || {
                rewrite_step(&definition, &subject, &mut FreshCounter::default())
            })
        };
        if applies {
            let result = result(k_rust_backend::evaluation::EvaluationMode::Proof);
            let RewriteResult::Finished(applied) = result else {
                panic!("({index}, {value}) should rewrite: {result:?}");
            };
            assert_eq!(applied.pattern.term, internal_term(&definition, "done{}()"));
            assert!(applied.pattern.constraints.is_empty());
        } else {
            use k_rust_backend::open_point::{ReadingMode, ReadingScope};
            for evaluation in [
                k_rust_backend::evaluation::EvaluationMode::Execution,
                k_rust_backend::evaluation::EvaluationMode::Proof,
            ] {
                let scope = ReadingScope::enter(ReadingMode::Default);
                assert_eq!(
                    result(evaluation),
                    RewriteResult::Stuck(subject.clone()),
                    "({index}, {value}) {evaluation:?}"
                );
                assert!(
                    scope
                        .readings()
                        .iter()
                        .any(|reading| reading.parameter == "list-off-range"
                            && reading.reading == "no-value"),
                    "({index}, {value}) {evaluation:?}: {:?}",
                    scope.readings()
                );
            }
            // A strict run stops at the step, naming the rule and the point, with the subject
            // unchanged: the match has no opaque atom to carry the split.
            {
                let scope = ReadingScope::enter(ReadingMode::Strict);
                let stopped = result(k_rust_backend::evaluation::EvaluationMode::Execution);
                assert!(
                    matches!(
                        &stopped,
                        RewriteResult::Indeterminate {
                            pattern,
                            reason: IndeterminateReason::OpenPoint { rule_id, points, .. },
                        } if *pattern == subject
                            && rule_id == "list-update-pattern"
                            && *points ==k_rust_backend::open_point::OpenPoint::LIST_OFF_RANGE
                    ),
                    "({index}, {value}) strict: {stopped:?}"
                );
                assert_eq!(scope.readings(), [], "({index}, {value}) strict");
            }
            // Work that holds in every reading, a withholding scope's or work outside every
            // run, neither refutes nor takes the match: the step is indeterminate on a match
            // whose remainder (the base list's update against the subject's list) is undecided,
            // with the subject unchanged, taking no reading and not stopping.
            for withholding in [true, false] {
                let scope = withholding.then(ReadingScope::withholding);
                let undecided = result(k_rust_backend::evaluation::EvaluationMode::Proof);
                assert!(
                    matches!(
                        &undecided,
                        RewriteResult::Indeterminate {
                            pattern,
                            reason: IndeterminateReason::Match { remainder, .. },
                        } if *pattern == subject && !remainder.is_empty()
                    ),
                    "({index}, {value}) withholding {withholding}: {undecided:?}"
                );
                if let Some(scope) = scope {
                    assert_eq!(scope.readings(), [], "({index}, {value})");
                    assert_eq!(scope.opened(), None, "({index}, {value})");
                }
            }
        }
    }
}

/// The coverage fixtures (`rewrite-coverage.kore`, `cell-map-coverage.kore`,
/// `cell-set-coverage.kore`) model kompiled heating and lookup texts, so their builders here add
/// kompile's no-confusion and injectivity sentences for the constructors
/// (`support::with_constructor_axioms`): the tests' subject is the anywhere heads' rigidity, and
/// a constructor root they meet is apart from another, or decomposed, by a written sentence,
/// not by kk:t396-ctor-attribute-alone. The fixture files stay bare; other modules read them.
fn rewrite_coverage_definition() -> BackendDefinition {
    let syntax = with_constructor_axioms(
        parse_definition(include_str!("../fixtures/rewrite-coverage.kore"))
            .expect("coverage fixture should parse"),
    );
    BackendDefinition::internalize(&syntax, "REWRITE-COVERAGE")
        .expect("coverage fixture should internalize")
}

/// The anywhere heads of the coverage fixtures, each declared `[anywhere{}(), injective{}()]`
/// beside its one-value sentence: `box` and `overloadedList` in `rewrite-coverage.kore`, `heat`
/// in the cell-map and cell-set ones.
const REWRITE_COVERAGE_HEADS: [&str; 2] = ["box", "overloadedList"];
const CELL_COVERAGE_HEADS: [&str; 1] = ["heat"];

/// kk:t493-injective-attribute-alone's default `injectivity-unless-equated`, as a scope records it.
const INJECTIVITY_UNLESS_EQUATED: k_rust_backend::open_point::ParameterReading =
    k_rust_backend::open_point::ParameterReading::at(
        k_rust_backend::open_point::OpenPoint::INJECTIVE_ATTRIBUTE_MEANING,
        "injectivity-unless-equated",
    );

/// The reading `hook-carries` of hook-at-declared-sort, as a scope records it; a named constant,
/// so `cargo check --tests` checks the reading against the registry row.
const HOOK_CARRIES: k_rust_backend::open_point::ParameterReading =
    k_rust_backend::open_point::ParameterReading::at(
        k_rust_backend::open_point::OpenPoint::HOOK_AT_DECLARED_SORT,
        "hook-carries",
    );

/// The rigid contrast of a coverage fixture: `source` with each head it declares
/// `[anywhere{}(), injective{}()]` declared with `functional{}()` beside those attributes, and
/// nothing else changed.
///
/// The fixtures' heads are plain (neither `function` nor `functional`), and `anywhere{}()` adds
/// no sentence (`kk:t490`), so under the never-rigid ruling their normal forms are not rigid: a
/// rule's pattern rooted at one is neither refuted by another root nor decomposed, and the
/// heating rule (priority 40) stays open on every cell, ahead of the rules below it. With
/// `functional{}()` beside `anywhere{}()` the head is the rigid equation head, whose readings
/// the heating and lookup tests are about; the fixture modules themselves stay as they are,
/// since other tests read them.
fn rigid_coverage_definition(source: &str, module: &str, heads: &[&str]) -> BackendDefinition {
    let source = source.replace(
        "[anywhere{}(), injective{}()]",
        "[functional{}(), anywhere{}(), injective{}()]",
    );
    let syntax = with_constructor_axioms(
        parse_definition(&source).expect("rigid coverage definition should parse"),
    );
    let definition = BackendDefinition::internalize(&syntax, module)
        .expect("rigid coverage definition should internalize");
    assert_rigid_heads(&definition, heads, true);
    definition
}

/// Asserts that each of `heads` has rigid normal forms exactly when `rigid`.
fn assert_rigid_heads(definition: &BackendDefinition, heads: &[&str], rigid: bool) {
    for head in heads {
        let attributes = &definition.symbols()[*head].attributes;
        assert_eq!(attributes.head_role(), HeadRole::EquationHead, "{head}");
        assert_eq!(attributes.has_rigid_normal_forms(), rigid, "{head}");
    }
}

/// Whether `result` is the step left open at the plain-head heating rule: the rule's pattern
/// `heat(HOLE, K1)` (or `box(E)`) is not refuted against a cell's head, and the equality it
/// leaves is a condition only a solver could decide, which `NoSolver` does not.
fn left_open_at(result: &RewriteResult, rule: &str) -> bool {
    matches!(
        result,
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::Smt {
                rule_id,
                error: SmtError::Unavailable,
            },
            ..
        } if rule_id == rule
    )
}

/// Whether `result` is the step withheld at the rigid heating rule `rule` as an undecided
/// match: the rigid `heat(HOLE, K1)` against a cell's injected head (`inj{Int, KItem}(0)`,
/// `inj{Stmt, KItem}(stmt())`) is unstated, since `heat` is an `anywhere{}()` head, outside
/// kk:t401-inj-ctor-distinct's scope (ruling a8 (b), APARTSTEP), so the match neither holds nor
/// is refuted.
fn withheld_at(result: &RewriteResult, rule: &str) -> bool {
    matches!(
        result,
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::Match { rule_id, .. },
            ..
        } if rule_id == rule
    )
}

/// The reason of an indeterminate `result`, for an assertion's message.
fn indeterminate_reason(result: &RewriteResult) -> String {
    match result {
        RewriteResult::Indeterminate { reason, .. } => format!("{reason:?}"),
        _ => "not indeterminate".to_owned(),
    }
}

fn cell_map_coverage_definition() -> BackendDefinition {
    let syntax = with_constructor_axioms(
        parse_definition(include_str!("../fixtures/cell-map-coverage.kore"))
            .expect("cell-map coverage fixture should parse"),
    );
    let definition = BackendDefinition::internalize(&syntax, "CELL-MAP-COVERAGE")
        .expect("cell-map coverage fixture should internalize");
    assert_rigid_heads(&definition, &CELL_COVERAGE_HEADS, false);
    definition
}

fn rigid_cell_map_coverage_definition() -> BackendDefinition {
    rigid_coverage_definition(
        include_str!("../fixtures/cell-map-coverage.kore"),
        "CELL-MAP-COVERAGE",
        &CELL_COVERAGE_HEADS,
    )
}

fn cell_map_thread(definition: &BackendDefinition, key: &str, head: &str) -> Term {
    internal_term(
        definition,
        &format!(
            "mapItem{{}}(\\dv{{SortKey{{}}}}(\"{key}\"), thread{{}}(\\dv{{SortKey{{}}}}(\"{key}\"), kseq{{}}({head}, dotk{{}}())))"
        ),
    )
}

fn cell_map_state(definition: &BackendDefinition, entries: &[Term]) -> Pattern {
    let map = entries
        .iter()
        .cloned()
        .reduce(|left, right| {
            Term::application(
                definition.symbols()["mapConcat"].clone(),
                Vec::new(),
                vec![left, right],
            )
        })
        .expect("a cell-map test state has at least one thread");
    Pattern {
        term: Term::application(
            definition.symbols()["cellState"].clone(),
            Vec::new(),
            vec![map],
        ),
        constraints: Vec::new(),
    }
}

fn cell_set_coverage_definition() -> BackendDefinition {
    let syntax = with_constructor_axioms(
        parse_definition(include_str!("../fixtures/cell-set-coverage.kore"))
            .expect("cell-set coverage fixture should parse"),
    );
    let definition = BackendDefinition::internalize(&syntax, "CELL-SET-COVERAGE")
        .expect("cell-set coverage fixture should internalize");
    assert_rigid_heads(&definition, &CELL_COVERAGE_HEADS, false);
    definition
}

fn rigid_cell_set_coverage_definition() -> BackendDefinition {
    rigid_coverage_definition(
        include_str!("../fixtures/cell-set-coverage.kore"),
        "CELL-SET-COVERAGE",
        &CELL_COVERAGE_HEADS,
    )
}

fn cell_set_task(definition: &BackendDefinition, head: &str) -> Term {
    internal_term(
        definition,
        &format!("setItem{{}}(task{{}}(kseq{{}}({head}, dotk{{}}())))"),
    )
}

fn cell_set_state(definition: &BackendDefinition, entries: &[Term]) -> Pattern {
    let set = entries
        .iter()
        .cloned()
        .reduce(|left, right| {
            Term::application(
                definition.symbols()["setConcat"].clone(),
                Vec::new(),
                vec![left, right],
            )
        })
        .expect("a cell-set test state has at least one task");
    Pattern {
        term: Term::application(
            definition.symbols()["cellState"].clone(),
            Vec::new(),
            vec![set],
        ),
        constraints: Vec::new(),
    }
}

/// The heating rule's pattern `heat(HOLE, K1)` against a thread whose head is an injected
/// integer or statement: with the rigid `heat` (`functional{}()` beside `anywhere{}()`) the
/// match was refuted and the fallback applied; re-expected (cause: APARTSTEP, ruling a8 (b)):
/// `heat` is an `anywhere{}()` head, outside kk:t401-inj-ctor-distinct's scope, so nothing
/// states its application apart from the injected head, and the step is withheld at the
/// heating rule ([`withheld_at`]) rather than passing to the fallback. Re-expected for the
/// fixture's plain `heat` under the never-rigid ruling (`anywhere{}()` adds no sentence,
/// `kk:t490`): `heat(HOLE, K1)` is not refuted against `inj(0)`, so the heating rule stays open
/// ahead of the fallback.
#[test]
fn cell_map_heating_withholds_rigid_heads_against_injected_heads() {
    let int_head = r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0"))"#;
    let stmt_head = "inj{SortStmt{}, SortKItem{}}(stmt{}())";
    let states = |definition: &BackendDefinition| {
        [
            vec![cell_map_thread(definition, "first", int_head)],
            vec![
                cell_map_thread(definition, "first", int_head),
                cell_map_thread(definition, "second", stmt_head),
            ],
        ]
        .map(|entries| cell_map_state(definition, &entries))
    };

    let definition = rigid_cell_map_coverage_definition();
    for subject in states(&definition) {
        let result = rewrite_step(&definition, &subject, &mut FreshCounter::default());
        assert!(
            withheld_at(&result, "heat"),
            "an unstated heating match withholds the step: {}",
            indeterminate_reason(&result)
        );
    }

    let definition = cell_map_coverage_definition();
    for subject in states(&definition) {
        let result = rewrite_step(&definition, &subject, &mut FreshCounter::default());
        assert!(left_open_at(&result, "heat"), "{result:?}");
    }
}

/// With the rigid `heat`, the literal `heat(expA, expB)` selected its thread, the other
/// thread's injected integer refuted; re-expected (cause: APARTSTEP, ruling a8 (b)): the
/// injected integer is not refuted against the rigid `heat(HOLE, K1)` either, so the step is
/// withheld at the heating rule. Re-expected for the fixture's plain `heat` under the
/// never-rigid ruling (`kk:t490`): the injected integer is not refuted against
/// `heat(HOLE, K1)`, so the step stays open at the heating rule. The rigid step is recorded in
/// a default-mode step (a8 Q74 (2)): the fixture's map is of a sort of its own.
#[test]
fn cell_map_heating_withholds_the_literal_anywhere_head_beside_an_injected_head() {
    let state = |definition: &BackendDefinition| {
        let other = cell_map_thread(
            definition,
            "first",
            r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0"))"#,
        );
        let matching = cell_map_thread(
            definition,
            "second",
            "inj{SortExp{}, SortKItem{}}(heat{}(expA{}(), expB{}()))",
        );
        (
            cell_map_state(definition, &[other.clone(), matching]),
            other,
        )
    };

    let definition = rigid_cell_map_coverage_definition();
    let (subject, _) = state(&definition);
    // The fixture's thread map is a Map sort of the text's own (no `cell{}()` symbol makes it a
    // cell collection, kk:t405-hook-attribute [ruling.kore] (5)): the value of the selected
    // entry beside the other one rests on the reading `hook-carries` of hook-at-declared-sort
    // (kk:t207-hook-result-sort (6), (7)). Work taking no reading leaves the step undecided.
    assert!(
        matches!(
            rewrite_step(&definition, &subject, &mut FreshCounter::default()),
            RewriteResult::Indeterminate { .. }
        ),
        "work taking no reading selects no entry"
    );
    // Re-expected (cause: APARTSTEP, ruling a8 (b)): the other thread's injected integer is no
    // longer refuted against the rigid `heat(HOLE, K1)` (`heat` is an `anywhere{}()` head,
    // outside kk:t401-inj-ctor-distinct's scope), so the literal head selects no entry alone and
    // a default-mode step is withheld at the heating rule, which `heated(second, expA, expB,
    // other)` it selected before, taking `hook-carries` (a8 Q74 (2)). The withheld step decides
    // no entry's value, so it rests on no reading and records none.
    let (result, readings) = {
        let scope = k_rust_backend::open_point::ReadingScope::enter(
            k_rust_backend::open_point::ReadingMode::Default,
        );
        let result = rewrite_step(&definition, &subject, &mut FreshCounter::default());
        (result, scope.readings())
    };
    assert!(
        withheld_at(&result, "heat"),
        "the literal heating head selects no entry beside the injected integer: {} {readings:?}",
        indeterminate_reason(&result)
    );
    assert!(readings.is_empty(), "{readings:?}");

    let definition = cell_map_coverage_definition();
    let (subject, _) = state(&definition);
    let result = rewrite_step(&definition, &subject, &mut FreshCounter::default());
    assert!(left_open_at(&result, "heat"), "{result:?}");
}

/// The Set-cell form of the two cell-map tests above: with the rigid `heat`, injected integer and
/// statement heads were refuted (the fallback applied); re-expected (cause: APARTSTEP, ruling a8
/// (b), an `anywhere{}()` head against an injection is unstated): the step is withheld at the
/// heating rule. The literal head does not select its
/// element alone: the other element `expA()` is a constructor against the rigid
/// `heat(HOLE, K1)`, an `anywhere{}()` symbol that heads no equation carrying the axiom
/// attribute `anywhere{}()` (outside kk:t818-kore-anywhere-apart's scope, its (7)), at which no
/// equation applies: ruling a8's case (d), KK-KRUST-L3-UNSTATED-APARTNESS, so the step is
/// withheld at the heating rule (re-expected from the literal
/// head's selection, which read `expA()` apart from every `heat` value without a sentence).
/// Re-expected for the fixture's plain `heat` under the never-rigid ruling (`kk:t490`): neither
/// the integer head nor the constructor `expA` is refuted against `heat(HOLE, K1)`, so every
/// state stays open at the heating rule.
#[test]
fn cell_set_heating_withholds_rigid_heads_and_a_constructor_beside_the_literal_head() {
    let int_head = r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0"))"#;
    let stmt_head = "inj{SortStmt{}, SortKItem{}}(stmt{}())";
    let impossible = |definition: &BackendDefinition| {
        [
            vec![cell_set_task(definition, int_head)],
            vec![
                cell_set_task(definition, int_head),
                cell_set_task(definition, stmt_head),
            ],
        ]
        .map(|entries| cell_set_state(definition, &entries))
    };
    let literal = |definition: &BackendDefinition| {
        let other = cell_set_task(definition, "inj{SortExp{}, SortKItem{}}(expA{}())");
        let matching = cell_set_task(
            definition,
            "inj{SortExp{}, SortKItem{}}(heat{}(expA{}(), expB{}()))",
        );
        (
            cell_set_state(definition, &[other.clone(), matching]),
            other,
        )
    };

    let definition = rigid_cell_set_coverage_definition();
    for subject in impossible(&definition) {
        // No task the heating pattern takes is among the subject's, but the pattern's task stands
        // beside the collection's frame, which may hold it again: under the reading `rest` of
        // hook-at-declared-sort that overlap's value is the interpretation's, so the refutation
        // reads the point (`matching::collections::element_held_by_no_subject_element`).
        // Re-expected (cause: APARTSTEP, ruling a8 (b)): the rigid `heat(HOLE, K1)` is not
        // refuted against an injected head (`heat` is an `anywhere{}()` head, outside
        // kk:t401-inj-ctor-distinct's scope), so the step is withheld at the heating rule
        // instead of passing to the fallback.
        let (result, readings) = {
            let scope = k_rust_backend::open_point::ReadingScope::enter(
                k_rust_backend::open_point::ReadingMode::Default,
            );
            let result = rewrite_step(&definition, &subject, &mut FreshCounter::default());
            (result, scope.readings())
        };
        assert!(
            withheld_at(&result, "heat"),
            "an unstated Set-cell heating match withholds the step: {} {readings:?}",
            indeterminate_reason(&result)
        );
        assert_eq!(
            readings,
            [HOOK_CARRIES],
            "{}",
            indeterminate_reason(&result)
        );
    }
    // The Set match keeps the element pair `expA()` / `heat(HOLE, K1)` as its remainder, so the
    // step is withheld at `heat` as an undecided match: the collection solver drops the element
    // match's undecided reason (`PairSolution::Indeterminate` carries none), so it does not yet
    // carry the case (d) fact `MissingFact::Apartness` through (TODO: carry it, then pin
    // `IndeterminateReason::UnstatedFact` here).
    let (subject, _) = literal(&definition);
    let result =
        taking_hook_carries(|| rewrite_step(&definition, &subject, &mut FreshCounter::default()));
    assert!(
        matches!(
            &result,
            RewriteResult::Indeterminate {
                reason: IndeterminateReason::Match { rule_id, .. },
                ..
            } if rule_id == "heat"
        ),
        "{result:?}"
    );

    let definition = cell_set_coverage_definition();
    for subject in impossible(&definition) {
        // The heating pattern's task beside the frame reads hook-at-declared-sort here too (work
        // taking no reading leaves the match undecided there, at the point); a default-mode step
        // takes `hook-carries` and is then left open at `heat`'s plain head.
        let result = taking_hook_carries(|| {
            rewrite_step(&definition, &subject, &mut FreshCounter::default())
        });
        assert!(left_open_at(&result, "heat"), "{result:?}");
    }
    // The literal subject holds `heat(expA(), expB())`, which the undecided match leaves to the
    // step's unification against `heat(HOLE, K1)`: that decomposes it under `heat`'s injectivity
    // (moved from `hook-carries` alone with kk:t493's default; the outcome is unchanged).
    let subject = literal(&definition).0;
    let result = taking_hook_carries_and_heat_injectivity(|| {
        rewrite_step(&definition, &subject, &mut FreshCounter::default())
    });
    assert!(left_open_at(&result, "heat"), "{result:?}");
}

/// Two Set elements whose heads are literal `heat` applications, each a candidate of the heating
/// rule: all mode keeps both, any mode one. The modes are compared at the rigid `heat`
/// (`functional{}()` beside `anywhere{}()`), whose candidates are told apart by their arguments
/// through `heat`'s injectivity where no certificate fixes their roots, and at the fixture's
/// plain `heat`. The fixture's plain `heat` is never rigid (`anywhere{}()` adds no
/// sentence, `kk:t490`), so matching `heat(HOLE, K1)` against either element is not decomposed;
/// but it has one value by its written functional sentence and no equation has its application
/// as its left side, so kk:t493's default `injectivity-unless-equated` states its injectivity,
/// and the step's unification decomposes both candidates and tells them apart: the modes part
/// there too (re-expected from open at the heating rule).
#[test]
fn any_mode_keeps_one_collection_candidate_while_all_keeps_both() {
    let state = |definition: &BackendDefinition| {
        cell_set_state(
            definition,
            &[
                cell_set_task(
                    definition,
                    "inj{SortExp{}, SortKItem{}}(heat{}(expA{}(), expB{}()))",
                ),
                cell_set_task(
                    definition,
                    "inj{SortExp{}, SortKItem{}}(heat{}(expB{}(), expA{}()))",
                ),
            ],
        )
    };
    {
        let definition = cell_set_coverage_definition();
        let subject = state(&definition);
        // The heating pattern's task beside the frame reads hook-at-declared-sort, so each mode
        // steps in a default-mode scope, which takes `hook-carries`. Both elements are `heat`
        // applications, which the match leaves undecided at `heat`'s plain head and the step's
        // unification decomposes against `heat(HOLE, K1)` under `heat`'s injectivity, so the
        // modes part as under the rigid `heat` below (moved from open at `heat` with kk:t493's
        // default).
        let all = taking_hook_carries_and_heat_injectivity(|| {
            rewrite_step(&definition, &subject, &mut FreshCounter::default())
        });
        let any = taking_hook_carries_and_heat_injectivity(|| {
            rewrite_step_sequential_with_solver(
                &definition,
                &subject,
                &mut FreshCounter::default(),
                &NoSolver,
            )
        });
        assert!(
            matches!(&all, RewriteResult::Branch { branches, .. } if branches.len() == 2),
            "{all:?}"
        );
        assert!(
            matches!(&any, RewriteResult::Finished(applied)
                if applied.unique_id == "heat" && applied.pattern.constraints.is_empty()),
            "{any:?}"
        );
    }
    let definition = rigid_cell_set_coverage_definition();
    let subject = state(&definition);

    // The rigid `heat` is one way by `injective{}()` too, and its two candidates are told apart
    // by their apart arguments: where neither application carries the simplifier's certificate,
    // which alone would show its root fixed without a reading, the search lifts the apart
    // argument pair through `heat` by kk:t493's default, which it takes there because it
    // decides the pair (re-expected from `hook-carries` alone: the search left such a pair
    // undecided before it read the default, and the outcome is unchanged).
    let RewriteResult::Branch { branches, .. } =
        taking_readings(&[HOOK_CARRIES, INJECTIVITY_UNLESS_EQUATED], || {
            rewrite_step(&definition, &subject, &mut FreshCounter::default())
        })
    else {
        panic!("all mode must retain both Set candidates");
    };
    assert_eq!(branches.len(), 2);

    let before = snapshot();
    let result = taking_readings(&[HOOK_CARRIES, INJECTIVITY_UNLESS_EQUATED], || {
        rewrite_step_sequential_with_solver(
            &definition,
            &subject,
            &mut FreshCounter::default(),
            &NoSolver,
        )
    });
    let delta = snapshot().delta(&before);
    let RewriteResult::Finished(applied) = result else {
        panic!("any mode must retain one Set candidate: {result:?}");
    };
    assert_eq!(applied.unique_id, "heat");
    assert!(applied.pattern.constraints.is_empty());
    assert_eq!(delta.get(Counter::RewriteRulesApplied), 1);
}

fn ground_anywhere_defense_source() -> String {
    include_str!("../fixtures/rewrite-coverage.kore").replace(
        "endmodule []",
        r#"axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(state{}(ordinaryFunction{}(E:SortS{})), \top{SortS{}}()),
    heated{}(E:SortS{})
  ) [label{}("ground-defense"), priority{}("41")]
endmodule []"#,
    )
}

fn ground_anywhere_defense_definition() -> BackendDefinition {
    let syntax = with_constructor_axioms(
        parse_definition(&ground_anywhere_defense_source())
            .expect("ground defense definition should parse"),
    );
    BackendDefinition::internalize(&syntax, "REWRITE-COVERAGE")
        .expect("ground defense definition should internalize")
}

fn rigid_rewrite_coverage_definition() -> BackendDefinition {
    rigid_coverage_definition(
        include_str!("../fixtures/rewrite-coverage.kore"),
        "REWRITE-COVERAGE",
        &REWRITE_COVERAGE_HEADS,
    )
}

/// The constructor `id()` under `state` against the heating rule's `state(box(E))`. With the
/// rigid `box` (`functional{}()` beside `anywhere{}()`) the roots differ, and `box` heads the
/// fixture's one anywhere equation, which has no requires clause (its premise holds only `\top`
/// and the argument's membership): a production kk:t818-kore-anywhere-apart's row
/// `kore-anywhere-apart` speaks of (its (7)), at which no equation applies. Under the row's
/// default `congruence-apart` that normal form shares no element with `id()`, so a default run
/// refutes the heating rule, records the reading, and the lookup applies. Outside a run the row
/// is open: under `written-only` the two may share an element, so the heating rule stays open
/// as an undecided match and blocks the lookup. Re-expected for the fixture's plain `box` under
/// the never-rigid ruling (`anywhere{}()` adds no sentence, `kk:t490`): `box(E)` is not refuted
/// against `id()`, so the step stays open at the heating rule.
#[test]
fn a_constructor_against_a_concrete_anywhere_production_reads_the_anywhere_row() {
    let subject = |definition: &BackendDefinition| Pattern {
        term: internal_term(definition, "state{}(id{}())"),
        constraints: Vec::new(),
    };

    let definition = rigid_rewrite_coverage_definition();
    let rigid_subject = subject(&definition);
    assert!(rigid_subject.term.attributes().constructor_like);
    {
        let scope = crate::support::default_run();
        let mut fresh = FreshCounter::default();
        let result = rewrite_step(&definition, &rigid_subject, &mut fresh);
        let RewriteResult::Finished(applied) = result else {
            panic!("congruence-apart refutes the heating rule, so the lookup applies: {result:?}");
        };
        assert_eq!(applied.unique_id, "lookup");
        assert!(
            scope.readings().contains(&crate::support::CONGRUENCE_APART),
            "{:?}",
            scope.readings()
        );
        assert_eq!(fresh.next_index(), 0);
    }
    let mut fresh = FreshCounter::default();
    let result = rewrite_step(&definition, &rigid_subject, &mut fresh);
    assert!(
        matches!(
            &result,
            RewriteResult::Indeterminate {
                reason: IndeterminateReason::Match { rule_id, .. },
                ..
            } if rule_id == "heat"
        ),
        "outside a run the row is open: {result:?}"
    );
    assert_eq!(fresh.next_index(), 0);

    let definition = rewrite_coverage_definition();
    assert_rigid_heads(&definition, &REWRITE_COVERAGE_HEADS, false);
    let mut fresh = FreshCounter::default();
    let result = rewrite_step(&definition, &subject(&definition), &mut fresh);
    assert!(left_open_at(&result, "heat"), "{result:?}");
    assert_eq!(fresh.next_index(), 0);
}

#[test]
fn concrete_instantiation_coverage_is_checked_after_requires() {
    for (requires, binds) in [
        (r"\bottom{SortS{}}()", false),
        (r"\equals{SortS{},SortS{}}(id{}(), value{}())", false),
        (r"\equals{SortS{},SortS{}}(E:SortS{}, id{}())", true),
    ] {
        // The constructors' one-value sentences (form F1), written as a kompiled text writes
        // them: the binding of `E` to `id()` reads it as one element, which is not what this
        // test is about.
        let source = include_str!("../fixtures/rewrite-coverage.kore")
            .replace(
                r"state{}(box{}(E:SortS{})), \top{SortS{}}()",
                &format!("state{{}}(ordinaryFunction{{}}(E:SortS{{}})), {requires}"),
            )
            .replace(
                "endmodule []",
                r"  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, id{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, value{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, state{}(K0:SortS{}))) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, heated{}(K0:SortS{}))) []
endmodule []",
            );
        let definition =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "REWRITE-COVERAGE")
                .unwrap();
        let subject = Pattern {
            term: internal_term(&definition, "state{}(id{}())"),
            constraints: Vec::new(),
        };
        let solver = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Contingent),
        };
        let mut fresh = FreshCounter::default();
        // The step to `heated(id())` writes a constructor written with its F1 sentence, whose
        // count rests on kk:t400's `one-value` (ruling a8 (1)), which work outside every run
        // withholds. That count is not this test's subject, so the step runs in a default-mode
        // scope, which takes it.
        let _run = crate::support::default_run();
        let result = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver);
        if binds {
            let RewriteResult::Branch { branches, .. } = result else {
                panic!("requires must complete the substitution: {result:?}");
            };
            let heated = branches
                .iter()
                .find(|branch| branch.unique_id == "heat")
                .expect("the covered high-priority branch remains visible");
            assert_eq!(
                heated.pattern.term,
                internal_term(&definition, "heated{}(id{}())")
            );
            assert_eq!(
                heated.pattern.constraints,
                vec![Predicate::Equals(
                    internal_term(&definition, "ordinaryFunction{}(id{}())"),
                    internal_term(&definition, "id{}()"),
                )],
                "binding E must preserve the unresolved function equality",
            );
        } else {
            let RewriteResult::Finished(applied) = result else {
                panic!("a false requires must reject before coverage: {result:?}");
            };
            assert_eq!(applied.pattern.term, internal_term(&definition, "done{}()"));
        }
        assert_eq!(fresh.next_index(), 0);
    }
}

/// The anywhere equation `box(X) = value() requires X in value()` normalizes `box(value())`, and
/// with the rigid `box` (`functional{}()` beside `anywhere{}()`) the ground `state(box(id()))`
/// is a covered instance of the heating rule's `state(box(E))`. Re-expected for the fixture's
/// plain `box` under the never-rigid ruling (`anywhere{}()` adds no sentence, `kk:t490`): the
/// equation still fires, but `box(E)` against `box(id())` is not decomposed, so the step stays
/// open at the heating rule.
#[test]
fn anywhere_normalization_and_covered_matching_remain_available() {
    let definition = rewrite_coverage_definition();
    let term = internal_term(&definition, "state{}(box{}(value{}()))");
    let normalized =
        crate::support::unstopped::simplify(&definition, &term, SimplificationOptions::default())
            .unwrap();
    assert_eq!(
        normalized.term,
        internal_term(&definition, "state{}(value{}())")
    );
    let subject = |definition: &BackendDefinition| Pattern {
        term: internal_term(definition, "state{}(box{}(id{}()))"),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();
    let result = rewrite_step(&definition, &subject(&definition), &mut fresh);
    assert!(left_open_at(&result, "heat"), "{result:?}");
    assert_eq!(fresh.next_index(), 0);

    let definition = rigid_rewrite_coverage_definition();
    let rigid_subject = subject(&definition);
    assert!(!rigid_subject.term.attributes().constructor_like);
    assert!(rigid_subject.term.attributes().variables.is_empty());
    let mut fresh = FreshCounter::default();
    let RewriteResult::Finished(applied) = rewrite_step(&definition, &rigid_subject, &mut fresh)
    else {
        panic!("a covered anywhere match must still apply");
    };
    assert_eq!(
        applied.pattern.term,
        internal_term(&definition, "heated{}(id{}())")
    );
    assert_eq!(fresh.next_index(), 0);
}

/// A ground configuration is not narrowed to instantiate a rule's free variable: with the rigid
/// `box` and `overloadedList` (`functional{}()` beside `anywhere{}()`) the heating rule is
/// refuted and the step stops at `ground-defense`'s unbound `E`. Re-expected for the
/// fixture's plain heads under the never-rigid ruling (`kk:t490`): the step stops at the heating
/// rule's `E` instead, still without narrowing. Either stop is an undecided match naming the
/// application its variable's part was not decided against, not a match that reaches the
/// rule's instantiation with the variable unbound.
#[test]
fn ground_anywhere_fragments_do_not_enable_narrowing() {
    let subject = |definition: &BackendDefinition| Pattern {
        term: internal_term(definition, "state{}(overloadedList{}(id{}()))"),
        constraints: Vec::new(),
    };
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    // The plain heads: `box(E)` is not refuted against `overloadedList(id())`, so the heating
    // rule is reached first and its `E` is the variable the ground configuration does not
    // instantiate; it is still not narrowed.
    {
        let definition = ground_anywhere_defense_definition();
        assert_rigid_heads(&definition, &REWRITE_COVERAGE_HEADS, false);
        let mut fresh = FreshCounter::default();
        let result =
            rewrite_step_with_solver(&definition, &subject(&definition), &mut fresh, &solver);
        assert!(
            matches!(
                result,
                RewriteResult::Indeterminate { ref reason, .. }
                    if unbound_by_undecided_match(reason, "heat")
                        .is_some_and(|unbound| unbound.len() == 1)
            ),
            "{result:?}"
        );
        assert_eq!(
            fresh.next_index(),
            0,
            "a ground configuration must not be narrowed"
        );
    }
    let definition = rigid_coverage_definition(
        &ground_anywhere_defense_source(),
        "REWRITE-COVERAGE",
        &REWRITE_COVERAGE_HEADS,
    );
    let subject = subject(&definition);
    assert!(!subject.term.attributes().constructor_like);
    assert!(subject.term.concrete_after_normalization());
    let mut fresh = FreshCounter::default();
    let result = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver);
    assert!(
        matches!(
            result,
            RewriteResult::Indeterminate { ref reason, .. }
                if unbound_by_undecided_match(reason, "ground-defense")
                    .is_some_and(|unbound| unbound.len() == 1)
        ),
        "{result:?}"
    );
    assert_eq!(
        fresh.next_index(),
        0,
        "a ground configuration must not be narrowed"
    );
}

#[test]
fn symbolic_anywhere_fragments_still_enable_narrowing() {
    let definition = ground_anywhere_defense_definition();
    let subject = Pattern {
        term: internal_term(&definition, "state{}(overloadedList{}(SUBJECT:SortS{}))"),
        constraints: Vec::new(),
    };
    assert!(!subject.term.concrete_after_normalization());
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let mut fresh = FreshCounter::default();
    let RewriteResult::Branch { branches, .. } =
        rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("a symbolic configuration must retain narrowing")
    };
    assert!(
        branches
            .iter()
            .any(|branch| branch.unique_id == "ground-defense")
    );
    assert!(fresh.next_index() > 0);
}

/// A partial function `lam` that one equation evaluates on pairs, an unhooked `bagCat` with the
/// associativity, commutativity and unit axioms (which the backend does not match by), and two
/// rules whose left-hand sides meet them: `first` reads a pair under `state`, `sum` the first
/// operand of a `bagCat` under `sum`.
fn ground_narrowing_definition() -> BackendDefinition {
    let source = r#"[]
        module MAIN
            sort SortE{} []
            sort SortS{} []
            symbol one{}() : SortE{} [constructor{}(), total{}()]
            symbol two{}() : SortE{} [constructor{}(), total{}()]
            symbol three{}() : SortE{} [constructor{}(), total{}()]
            symbol pair{}(SortE{}, SortE{}) : SortE{} [constructor{}(), total{}()]
            symbol bagNil{}() : SortE{} [constructor{}(), total{}()]
            symbol bagCat{}(SortE{}, SortE{}) : SortE{} [functional{}(), unit{}(bagNil{}())]
            symbol lam{}(SortE{}) : SortE{} [function{}()]
            symbol state{}(SortE{}) : SortS{} [constructor{}(), total{}()]
            symbol first{}(SortE{}) : SortS{} [constructor{}(), total{}()]
            symbol sum{}(SortE{}) : SortS{} [constructor{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(\in{SortE{}, R}(P:SortE{}, pair{}(X:SortE{}, Y:SortE{})), \top{R}())
                ),
                \equals{SortE{}, R}(
                    lam{}(P:SortE{}),
                    \and{SortE{}}(pair{}(Y:SortE{}, X:SortE{}), \top{SortE{}}())
                )
            ) []
            axiom{R} \equals{SortE{}, R}(
                bagCat{}(bagCat{}(K1:SortE{}, K2:SortE{}), K3:SortE{}),
                bagCat{}(K1:SortE{}, bagCat{}(K2:SortE{}, K3:SortE{}))
            ) [assoc{}()]
            axiom{R} \equals{SortE{}, R}(
                bagCat{}(K1:SortE{}, K2:SortE{}),
                bagCat{}(K2:SortE{}, K1:SortE{})
            ) [comm{}()]
            axiom{R} \equals{SortE{}, R}(bagCat{}(K:SortE{}, bagNil{}()), K:SortE{}) [unit{}()]
            axiom{R} \equals{SortE{}, R}(bagCat{}(bagNil{}(), K:SortE{}), K:SortE{}) [unit{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(state{}(pair{}(A:SortE{}, B:SortE{})), \top{SortS{}}()),
                first{}(A:SortE{})
            ) [label{}("first")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(sum{}(bagCat{}(one{}(), B:SortE{})), \top{SortS{}}()),
                sum{}(B:SortE{})
            ) [label{}("sum")]
        endmodule []"#;
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// The left-hand-side variables `reason` leaves unbound where it is an undecided match of `rule`
/// on a variable-free configuration: the variables of its pairs' rule sides that its
/// substitution does not bind. `None` unless the reason is such a match naming at least one pair,
/// each with a subject side that holds no variable (the part of the configuration the rule's
/// part was not decided against).
fn unbound_by_undecided_match(
    reason: &IndeterminateReason,
    rule: &str,
) -> Option<BTreeSet<Variable>> {
    let IndeterminateReason::Match {
        rule_id,
        substitution,
        remainder,
    } = reason
    else {
        return None;
    };
    if rule_id != rule
        || remainder.is_empty()
        || remainder
            .iter()
            .any(|(_, subject)| !subject.attributes().variables.is_empty())
    {
        return None;
    }
    Some(
        remainder
            .iter()
            .flat_map(|(rule_side, _)| rule_side.attributes().variables.iter())
            .filter(|variable| !substitution.contains_key(*variable))
            .cloned()
            .collect(),
    )
}

/// Whether a pattern holds a variable a rewrite minted.
#[cfg(feature = "z3")]
fn holds_a_minted_variable(pattern: &Pattern) -> bool {
    format!("{pattern:?}").contains("Ex#")
}

#[cfg(feature = "z3")]
#[test]
fn execution_and_search_halt_instead_of_narrowing_a_variable_free_configuration() {
    // A variable-free configuration denotes at most one state: a rule variable the match leaves
    // unbound is fixed by that state wherever the rule applies, so an existential minted for it
    // only restates the configuration's unknown value. Execution and search end the path
    // undecided instead: an undecided match naming the part of the configuration the variables'
    // part of the left side was not decided against.
    let definition = ground_narrowing_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    for (subject, rule, missing) in [
        ("state{}(lam{}(three{}()))", "first", 2),
        (
            "sum{}(bagCat{}(bagCat{}(one{}(), two{}()), three{}()))",
            "sum",
            1,
        ),
        ("sum{}(bagCat{}(two{}(), one{}()))", "sum", 1),
    ] {
        let term = internal_term(&definition, subject);
        assert!(term.attributes().variables.is_empty(), "{subject}");
        assert!(!term.concrete_after_normalization(), "{subject}");
        let initial = Pattern {
            term,
            constraints: Vec::new(),
        };
        let execution = execute_with_solver(
            &definition,
            initial.clone(),
            ExecutionOptions {
                max_depth: 4,
                ..ExecutionOptions::default()
            },
            &solver,
        );
        let [leaf] = execution.leaves.as_slice() else {
            panic!("{subject}: expected one halted leaf: {execution:#?}");
        };
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Indeterminate(reason)
                    if unbound_by_undecided_match(reason, rule)
                        .is_some_and(|unbound| unbound.len() == missing)
            ),
            "{subject}: {execution:#?}"
        );
        assert_eq!(leaf.depth, 0, "{subject}");
        assert!(
            !holds_a_minted_variable(&leaf.pattern),
            "{subject}: {leaf:#?}"
        );

        let options = k_rust_backend::search::SearchOptions {
            max_depth: 4,
            ..k_rust_backend::search::SearchOptions::default()
        };
        let graph = k_rust_backend::search::search_graph_with_solver(
            &definition,
            initial.clone(),
            options.clone(),
            &solver,
        );
        let paths = k_rust_backend::search::search_paths_with_solver(
            &definition,
            initial,
            options,
            &solver,
        );
        for (incomplete, rendered) in [
            (&graph.incomplete, format!("{graph:#?}")),
            (&paths.incomplete, format!("{paths:#?}")),
        ] {
            assert!(
                matches!(
                    incomplete.as_slice(),
                    [k_rust_backend::search::IncompleteSearch::Indeterminate {
                        reason,
                        ..
                    }] if unbound_by_undecided_match(reason, rule)
                        .is_some_and(|unbound| unbound.len() == missing)
                ),
                "{subject}: {rendered}"
            );
            assert!(!rendered.contains("Ex#"), "{subject}: {rendered}");
        }
    }
}

#[cfg(feature = "z3")]
#[test]
fn execution_still_narrows_a_configuration_with_variables() {
    // A variable makes the configuration a set of states, and narrowing it states which of them
    // the rule applies to: the boundary is variable-freeness, not the application's head.
    let definition = ground_narrowing_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    for (subject, rule) in [
        ("state{}(lam{}(V:SortE{}))", "first"),
        ("sum{}(X:SortE{})", "sum"),
    ] {
        let execution = execute_with_solver(
            &definition,
            Pattern {
                term: internal_term(&definition, subject),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                max_depth: 1,
                ..ExecutionOptions::default()
            },
            &solver,
        );
        assert!(
            execution.leaves.iter().any(|leaf| {
                leaf.depth == 1
                    && holds_a_minted_variable(&leaf.pattern)
                    && leaf
                        .trace
                        .iter()
                        .any(|entry| format!("{entry:?}").contains(&format!("\"{rule}\"")))
            }),
            "{subject}: {execution:#?}"
        );
        assert!(
            execution.leaves.iter().all(|leaf| !matches!(
                leaf.halt_reason,
                HaltReason::Indeterminate(IndeterminateReason::Instantiation { .. })
            )),
            "{subject}: {execution:#?}"
        );
    }
}

#[test]
fn an_unhooked_commutative_application_is_not_structurally_distinct_from_its_swap() {
    // The boundary reads variable-freeness without widening concrete-after-normalization, which
    // also licenses structural apartness: `bagCat(one, two)` and `bagCat(two, one)` are equal
    // under the commutativity axiom.
    let definition = ground_narrowing_definition();
    let left = internal_term(&definition, "bagCat{}(one{}(), two{}())");
    let right = internal_term(&definition, "bagCat{}(two{}(), one{}())");
    assert!(!left.concrete_after_normalization());
    assert!(!left.structurally_distinct_after_normalization(&right));
}

#[test]
fn symbolic_anywhere_matching_retains_fresh_arguments_and_complement() {
    let definition = rewrite_coverage_definition();
    let subject = Pattern {
        term: internal_term(&definition, "state{}(SUBJECT:SortS{})"),
        constraints: Vec::new(),
    };
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let mut fresh = FreshCounter::default();
    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("symbolic anywhere matching must narrow");
    };
    assert!(branches.iter().any(|branch| branch.unique_id == "heat"));
    assert_eq!(fresh.next_index(), 1);
    assert!(
        remainder
            .pattern
            .constraints
            .iter()
            .any(|predicate| matches!(predicate, Predicate::Not(inner)
            if matches!(inner.as_ref(), Predicate::Exists(..))))
    );
}

#[cfg(feature = "z3")]
#[test]
fn concrete_disequality_does_not_invent_an_operand() {
    let definition = kequal_rewrite_definition("state{}(equal{}(VALUE:SortValue{}, chosen{}()))");
    let subject = Pattern {
        term: internal_term(&definition, r#"state{}(\dv{SortBool{}}("false"))"#),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();
    // `false` is `equal(V, chosen())` for some `V` or for none; the match does not decide which,
    // so the step is an undecided match leaving `VALUE` unbound, with no operand minted.
    let result = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver);
    assert!(
        matches!(
            &result,
            RewriteResult::Indeterminate { reason, .. }
                if unbound_by_undecided_match(reason, "equality")
                    .is_some_and(|unbound| unbound.len() == 1)
        ),
        "{result:?}"
    );
    assert_eq!(fresh.next_index(), 0);
}

/// `SortS` carries a hook the backend does not know: the rule writes its literal as a value, an
/// opaque constant to the solver.
fn unresolved_function_rewrite_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol wrap{}(SortBool{}) : SortS{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                symbol not{}(SortBool{}) : SortBool{}
                    [function{}(), total{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        wrap{}(not{}(X:SortBool{})),
                        \top{SortS{}}()
                    ),
                    \dv{SortS{}}("done")
                ) [label{}("negated")]
            endmodule []"#,
    )
    .expect("function rewrite definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("function rewrite definition should internalize")
}

fn rigid_no_evaluators_rewrite_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol opaque{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                symbol state{}(SortInt{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        state{}(\dv{SortInt{}}("0")),
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("zero")]
            endmodule []"#,
    )
    .expect("rigid function rewrite definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("rigid function rewrite definition should internalize")
}

fn non_evaluable_function_rewrite_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                sort SortF{} []
                sort SortC{} []
                symbol wrap{}(SortF{}) : SortC{}
                    [constructor{}(), functional{}(), injective{}()]
                symbol foo{}(SortS{}) : SortF{}
                    [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortS{}) : SortF{}
                    [function{}(), total{}(), no-evaluators{}()]
                axiom{} \rewrites{SortC{}}(
                    \and{SortC{}}(
                        wrap{}(foo{}(X:SortS{})),
                        \top{SortC{}}()
                    ),
                    wrap{}(f{}(X:SortS{}))
                ) [label{}("to-non-evaluable")]
            endmodule []"#,
    )
    .expect("non-evaluable function definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("non-evaluable function definition should internalize")
}

#[test]
fn reports_smt_indeterminacy_after_rewriting_to_a_concrete_function_without_evaluators() {
    let definition = non_evaluable_function_rewrite_definition();
    let initial = Pattern {
        term: internal_term(&definition, r#"wrap{}(foo{}(\dv{SortS{}}("12")))"#),
        constraints: Vec::new(),
    };

    let execution = execute(
        &definition,
        initial,
        ExecutionOptions {
            max_depth: 2,
            ..ExecutionOptions::default()
        },
    );

    assert!(matches!(
        execution.leaves.as_slice(),
        [ExecutionLeaf {
            pattern: Pattern { term, constraints },
            depth: 1,
            halt_reason: HaltReason::Indeterminate(IndeterminateReason::Smt {
                rule_id,
                error: SmtError::Unavailable,
                ..
            }),
            ..
        }] if term == &internal_term(
            &definition,
            r#"wrap{}(f{}(\dv{SortS{}}("12")))"#,
        ) && constraints.is_empty() && rule_id == "to-non-evaluable"
    ));
}

fn kequal_rewrite_definition(lhs: &str) -> BackendDefinition {
    let source = r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortValue{} []
                sort SortState{} []
                hooked-symbol equal{}(SortValue{}, SortValue{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.eq")]
                symbol chosen{}() : SortValue{} [constructor{}()]
                symbol rejected{}() : SortValue{} [constructor{}()]
                symbol state{}(SortBool{}) : SortState{} [constructor{}()]
                symbol stateWithContext{}(SortBool{}, SortValue{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                axiom{R} \exists{R}(Val:SortValue{}, \equals{SortValue{}, R}(Val:SortValue{}, chosen{}())) []
                axiom{R} \exists{R}(Val:SortValue{}, \equals{SortValue{}, R}(Val:SortValue{}, rejected{}())) []
                axiom{R} \exists{R}(Val:SortState{}, \equals{SortState{}, R}(Val:SortState{}, state{}(K0:SortBool{}))) []
                axiom{R} \exists{R}(Val:SortState{}, \equals{SortState{}, R}(Val:SortState{}, stateWithContext{}(K0:SortBool{}, K1:SortValue{}))) []
                axiom{R} \exists{R}(Val:SortState{}, \equals{SortState{}, R}(Val:SortState{}, done{}())) []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        $LHS,
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("equality")]
            endmodule []"#
        .replace("$LHS", lhs);
    let syntax = parse_definition(&source).expect("K equality definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("K equality definition should internalize")
}

fn subject(definition: &BackendDefinition, value: &str) -> Pattern {
    let syntax = parse_pattern(&format!(r#"wrap{{}}(\dv{{SortS{{}}}}("{value}"))"#))
        .expect("subject should parse");
    Pattern {
        term: definition
            .admit_unverified(&syntax, &[])
            .internalize_term()
            .expect("subject should internalize"),
        constraints: Vec::new(),
    }
}

fn assert_constrained_rewrite_applies(attribute: &str, subject: &str) {
    let definition = definition(&format!(
        r#"
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(wrap{{}}(X:SortS{{}}), \top{{SortC{{}}}}()),
                done{{}}(\dv{{SortS{{}}}}("done"))
            ) [{attribute}, label{{}}("constrained-rewrite")]
            "#,
    ));
    let subject = Pattern {
        term: internal_term(&definition, subject),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Finished(applied) = rewrite_step(&definition, &subject, &mut fresh) else {
        panic!("concreteness attributes must not block rewrite rules");
    };
    assert_eq!(
        applied.pattern.term,
        internal_term(&definition, r#"done{}(\dv{SortS{}}("done"))"#)
    );
}

#[test]
fn concrete_rewrite_rules_apply_to_symbolic_configurations() {
    assert_constrained_rewrite_applies("concrete{}()", "wrap{}(Y:SortS{})");
}

#[test]
fn symbolic_rewrite_rules_apply_to_concrete_configurations() {
    assert_constrained_rewrite_applies("symbolic{}()", r#"wrap{}(\dv{SortS{}}("value"))"#);
}

#[test]
fn named_concreteness_lists_are_ignored_on_rewrite_rules() {
    assert_constrained_rewrite_applies("concrete{}(X:SortS{})", "wrap{}(Y:SortS{})");
}

#[test]
fn treats_an_undefined_matched_subterm_as_trivial() {
    let definition = definition(
        r#"
            symbol partial{}() : SortS{} [function{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("done"))
            ) [label{}("unwrap")]
            "#,
    );
    let partial = internal_term(&definition, "partial{}()");
    let subject = Pattern {
        term: internal_term(&definition, "wrap{}(partial{}())"),
        constraints: vec![Predicate::Not(Arc::new(Predicate::Ceil(partial)))],
    };
    let mut fresh = FreshCounter::default();

    let result = rewrite_step(&definition, &subject, &mut fresh);

    assert!(matches!(
        result,
        RewriteResult::Trivial(pattern, _) if pattern == subject
    ));
}

#[test]
fn rejects_a_symbolic_occurs_check_during_rewriting() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} []
                symbol pair{}(SortS{}, SortS{}) : SortS{} [constructor{}()]
                symbol nested{}(SortS{}) : SortS{} [constructor{}()]
                symbol done{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        pair{}(X:SortS{}, nested{}(X:SortS{})),
                        \top{SortS{}}()
                    ),
                    done{}()
                ) [label{}("cyclic")]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let subject = Pattern {
        term: internal_term(&definition, "pair{}(Y:SortS{}, Y:SortS{})"),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    // `Y = nested(Y)` has no solution only where `nested`'s terms are finite,
    // kk:t710-ctor-terms-finite's `generated`: a default-mode run takes it, records it, and
    // finds the rule does not apply; outside every run the refutation is not drawn and the
    // step is left undecided.
    assert!(matches!(
        rewrite_step(&definition, &subject, &mut fresh),
        RewriteResult::Indeterminate { .. }
    ));
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    assert_eq!(
        rewrite_step(&definition, &subject, &mut fresh),
        RewriteResult::Stuck(subject)
    );
    assert!(
        scope
            .readings()
            .iter()
            .any(|reading| reading.parameter == "constructor-terms-finite"
                && reading.reading == "generated")
    );
}

#[test]
fn internalizes_a_nested_bottom_rewrite_rhs_as_trivial() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(\dv{SortS{}}("start")),
                    \top{SortC{}}()
                ),
                wrap{}(\bottom{SortS{}}())
            ) [label{}("bottom")]
            "#,
    );
    let subject = Pattern {
        term: internal_term(&definition, r#"wrap{}(\dv{SortS{}}("start"))"#),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    // The undefined step depends on `rule-blocks-with-undefined-result`
    // (kk:t03-applied-rule-blocks): under `undefined-rhs-does-not-block` no rule applies to the
    // subject, which is final. A default-mode scope takes `applied-blocks`.
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    let result = rewrite_step(&definition, &subject, &mut fresh);
    drop(scope);

    assert!(
        matches!(
            &result,
            RewriteResult::Trivial(pattern, applications)
                if pattern == &subject
                    && matches!(applications.as_slice(), [TrivialApplication {
                        rule_id,
                        label: Some(label),
                        obligation: Predicate::False,
                        ..
                    }] if rule_id == "bottom" && label == "bottom")
        ),
        "{result:#?}"
    );
    let (execution, initial_status) =
        execute_disjunction_with_solver_and_observer_with_initial_status(
            &definition,
            vec![subject],
            ExecutionOptions::default(),
            &NoSolver,
            |_| {},
        );
    assert!(!initial_status.simplified_to_bottom());
    assert!(matches!(
        execution.leaves.as_slice(),
        [ExecutionLeaf {
            depth: 0,
            halt_reason: HaltReason::Trivial {
                depth: 1,
                rule_id: Some(rule_id),
                label: Some(label),
                obligation: Predicate::False,
                contradicted_total: None,
            },
            ..
        }] if rule_id == "bottom" && label == "bottom"
    ));
}

#[test]
fn initial_bottom_metadata_requires_completed_bottom_simplification_for_every_input() {
    let definition = definition("");
    let live = subject(&definition, "live");
    let mut bottom = subject(&definition, "bottom");
    bottom.constraints.push(Predicate::False);

    let (_, all_bottom) = execute_disjunction_with_solver_and_observer_with_initial_status(
        &definition,
        vec![bottom.clone(), bottom.clone()],
        ExecutionOptions::default(),
        &NoSolver,
        |_| {},
    );
    assert!(all_bottom.simplified_to_bottom());

    let (_, mixed) = execute_disjunction_with_solver_and_observer_with_initial_status(
        &definition,
        vec![bottom.clone(), live],
        ExecutionOptions {
            max_depth: 0,
            ..ExecutionOptions::default()
        },
        &NoSolver,
        |_| {},
    );
    assert!(!mixed.simplified_to_bottom());

    let (_, not_started) = execute_disjunction_with_solver_and_observer_with_initial_status(
        &definition,
        vec![bottom],
        ExecutionOptions {
            max_breadth: Some(0),
            ..ExecutionOptions::default()
        },
        &NoSolver,
        |_| {},
    );
    assert!(!not_started.simplified_to_bottom());
}

/// `pair(X, X /Int 0)` denotes `⌈X /Int 0⌉ ∧ pair(X, X /Int 0)`, and the ceil axiom makes
/// `⌈X /Int 0⌉` the false `0 =/=Int 0`: the initial configuration has no instance, so it is
/// vacuous before any step, as the same configuration with `⌈X /Int 0⌉` written as a constraint
/// is. `pair(X, 10 /Int X)` is defined where `X =/=Int 0`: with a solver that shows an instance
/// there, it stays a depth-bounded state whose leaf carries that definedness as its condition.
/// Without one, whether it has a defined instance is not decided, so it is not read as vacuous:
/// it stays the same depth-bounded state under the same condition.
#[test]
fn an_initial_configuration_empty_by_its_term_definedness_is_vacuous() {
    let definition = ceil_div_definition();
    let execute_with = |term: &str, solver: &dyn SmtSolver| {
        execute_disjunction_with_solver_and_observer_with_initial_status(
            &definition,
            vec![Pattern {
                term: internal_term(&definition, term),
                constraints: Vec::new(),
            }],
            ExecutionOptions {
                max_depth: 0,
                ..ExecutionOptions::default()
            },
            solver,
            |_| {},
        )
    };
    let execute = |term: &str| execute_with(term, &NoSolver);

    let (empty, empty_status) =
        execute(r#"pair{}(X:SortInt{}, divInt{}(X:SortInt{}, \dv{SortInt{}}("0")))"#);
    assert!(
        matches!(
            empty.leaves.as_slice(),
            [ExecutionLeaf {
                halt_reason: HaltReason::Vacuous { depth: 0, .. },
                ..
            }]
        ),
        "{:#?}",
        empty.leaves
    );
    assert!(empty_status.simplified_to_bottom());

    let defined_term = r#"pair{}(X:SortInt{}, divInt{}(\dv{SortInt{}}("10"), X:SortInt{}))"#;
    let (defined, defined_status) = execute_with(
        defined_term,
        &FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Contingent),
        },
    );
    assert!(
        matches!(
            defined.leaves.as_slice(),
            [ExecutionLeaf {
                halt_reason: HaltReason::DepthBound { open: None },
                ..
            }]
        ),
        "{:#?}",
        defined.leaves
    );
    assert!(!defined_status.simplified_to_bottom());

    let carried = |leaves: &[ExecutionLeaf]| -> Vec<Vec<Predicate>> {
        leaves
            .iter()
            .flat_map(|leaf| &leaf.diagnostics)
            .filter_map(|diagnostic| match diagnostic {
                BackendDiagnostic::UndefinedInitialInstances { definedness } => {
                    Some(definedness.clone())
                }
                _ => None,
            })
            .collect()
    };
    let shown_condition = carried(&defined.leaves);
    assert!(
        matches!(shown_condition.as_slice(), [definedness] if !definedness.is_empty()),
        "{:#?}",
        defined.leaves
    );

    let (undecided, undecided_status) = execute(defined_term);
    assert!(
        matches!(
            undecided.leaves.as_slice(),
            [ExecutionLeaf {
                halt_reason: HaltReason::DepthBound { open: None },
                depth: 0,
                ..
            }]
        ),
        "{:#?}",
        undecided.leaves
    );
    assert_eq!(carried(&undecided.leaves), shown_condition);
    assert!(!undecided_status.simplified_to_bottom());
}

#[test]
fn a_trivial_rule_shadows_lower_priority_rules() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                \and{SortC{}}(done{}(\dv{SortS{}}("discarded")), \bottom{SortC{}}())
            ) [label{}("trivial"), priority{}("50")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("fallback"))
            ) [label{}("fallback"), owise{}()]
            "#,
    );
    let initial = subject(&definition, "value");
    let mut fresh = FreshCounter::default();

    // Whether the undefined result blocks the fallback is `rule-blocks-with-undefined-result`
    // (kk:t03-applied-rule-blocks): a bare step, with no reading scope, takes no reading of it
    // and answers its open point; a default-mode one takes `applied-blocks`, and the trivial rule
    // shadows the fallback.
    let point = k_rust_backend::open_point::OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
    assert!(matches!(
        rewrite_step(&definition, &initial, &mut fresh),
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::OpenPoint { points: open, .. },
            ..
        } if open == point
    ));
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    assert!(matches!(
        rewrite_step(&definition, &initial, &mut fresh),
        RewriteResult::Trivial(pattern, _) if pattern == initial
    ));
    drop(scope);
    const APPLIED_BLOCKS: k_rust_backend::open_point::ParameterReading =
        k_rust_backend::open_point::ParameterReading::at(
            k_rust_backend::open_point::OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
            "applied-blocks",
        );
    let applied_blocks = APPLIED_BLOCKS;
    assert!(matches!(
        execute(&definition, initial.clone(), ExecutionOptions::default())
            .leaves
            .as_slice(),
        [leaf @ ExecutionLeaf {
            depth: 0,
            halt_reason: HaltReason::Trivial { .. },
            ..
        }] if leaf.readings() == [applied_blocks]
    ));
    let search = k_rust_backend::search::search_graph(
        &definition,
        initial,
        k_rust_backend::search::SearchOptions {
            search_type: k_rust_backend::search::SearchType::Final,
            ..k_rust_backend::search::SearchOptions::default()
        },
    );
    assert!(search.states.is_empty(), "{search:#?}");
}

fn symbolic_trivial_definition(include_fallback: bool) -> BackendDefinition {
    let fallback = if include_fallback {
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
                done{}(\dv{SortInt{}}("20"))
            ) [label{}("fallback"), priority{}("50")]
            "#
    } else {
        ""
    };
    symbolic_remainder_definition(&format!(
        r#"
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(
                    wrap{{}}(X:SortInt{{}}),
                    \equals{{SortBool{{}}, SortC{{}}}}(
                        lt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("0")),
                        \dv{{SortBool{{}}}}("true")
                    )
                ),
                \and{{SortC{{}}}}(
                    done{{}}(\dv{{SortInt{{}}}}("discarded")),
                    \bottom{{SortC{{}}}}()
                )
            ) [label{{}}("trivial"), priority{{}}("10")]
            {fallback}
            "#,
    ))
}

fn indeterminate_sat_solver() -> FixedSolver {
    FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    }
}

#[test]
fn a_trivial_rule_joins_the_group_remainder_symbolically() {
    let definition = symbolic_trivial_definition(true);
    let initial = symbolic_subject(&definition);
    let solver = indeterminate_sat_solver();
    let mut fresh = FreshCounter::default();

    // The trivial sub-case blocks the fallback, which may apply there, on
    // `rule-blocks-with-undefined-result`'s default (kk:t03-applied-rule-blocks), which a step
    // takes in a default-mode scope only.
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    let RewriteResult::Branch {
        branches,
        remainder,
        trivial,
        ..
    } = rewrite_step_with_solver(&definition, &initial, &mut fresh, &solver)
    else {
        panic!("the step should retain both the trivial sub-case and lower fallback");
    };
    assert_eq!(branches.len(), 1);
    assert_eq!(branches[0].unique_id, "fallback");
    assert!(remainder.is_none());
    let [trivial] = trivial.as_slice() else {
        panic!("expected one visible trivial sub-case");
    };
    assert_eq!(trivial.rule_id, "trivial");
    assert_eq!(trivial.label.as_deref(), Some("trivial"));
    // No other rule of its priority group applies, so its undefined instances are its whole
    // sub-case: a proper part of the subject, whose complement the fallback group is offered.
    assert_ne!(trivial.undefined, Predicate::True);
    assert!(
        branches[0]
            .pattern
            .constraints
            .contains(&Predicate::Not(Arc::new(trivial.undefined.clone()))),
        "{branches:#?}"
    );
    drop(scope);

    let execution = execute_with_solver(
        &definition,
        initial.clone(),
        ExecutionOptions::default(),
        &solver,
    );
    // The trivial sub-case is an undefined step of its own, reported before the successors;
    // the complement reaches the fallback exactly once.
    let [undefined, leaf] = execution.leaves.as_slice() else {
        panic!("expected the undefined step and the fallback: {execution:#?}");
    };
    assert!(
        matches!(&undefined.halt_reason, HaltReason::Trivial { depth: 1, rule_id: Some(rule), .. } if rule == "trivial"),
        "{undefined:#?}"
    );
    assert_eq!(undefined.pattern.term, initial.term);
    assert_eq!(
        undefined.pattern.constraints,
        vec![trivial.undefined.clone()]
    );
    assert!(matches!(leaf.halt_reason, HaltReason::Stuck));
    assert_eq!(written_value(&leaf.pattern.term), Some("20"));
    assert!(
        leaf.pattern
            .constraints
            .iter()
            .any(|predicate| matches!(predicate, Predicate::Not(_)))
    );
}

/// A probe observes one path (`probe`, "One path"): the step from `wrap(X)` leaves the
/// `Trivial` leaf of its undefined instances beside the `fallback` successor, two paths, so the
/// probe is told of a split at depth 0 and asked about no point of `fallback`, under both
/// strategies; a probe that is asked nothing leaves the result as it is.
#[test]
fn a_successor_beside_the_leaf_of_its_steps_undefined_instances_is_a_split_for_a_probe() {
    #[derive(Debug, PartialEq)]
    enum Asked {
        Point(StopSide, u64),
        Branched(u64),
        Ended(u64),
    }
    struct Recorder(Vec<Asked>);
    impl Probe for Recorder {
        fn observe(&mut self, point: &ProbeArrival<'_>) -> ProbeDecision {
            self.0.push(Asked::Point(point.side(), point.depth()));
            ProbeDecision::Continue
        }

        fn branched(&mut self, depth: u64) {
            self.0.push(Asked::Branched(depth));
        }

        fn ended(&mut self, leaf: &ProbeLeaf<'_>) {
            self.0.push(Asked::Ended(leaf.depth()));
        }
    }
    let definition = symbolic_trivial_definition(true);
    let solver = indeterminate_sat_solver();
    let fallback: BTreeSet<String> = ["fallback".to_owned()].into();
    for mode in [ExecutionMode::All, ExecutionMode::Any] {
        let options = ExecutionOptions {
            mode,
            probe_rules: ProbeRules {
                before: fallback.clone(),
                after: fallback.clone(),
            },
            ..ExecutionOptions::default()
        };
        let mut probe = Recorder(Vec::new());
        let probed = execute_with_probe(
            &definition,
            symbolic_subject(&definition),
            options.clone(),
            &solver,
            None,
            None,
            &mut probe,
        )
        .unwrap();
        assert_eq!(probe.0, [Asked::Branched(0)], "{mode:?}");
        let plain =
            execute_with_solver(&definition, symbolic_subject(&definition), options, &solver);
        assert_eq!(probed, plain, "{mode:?}");
        assert!(
            plain
                .leaves
                .iter()
                .any(|leaf| matches!(leaf.halt_reason, HaltReason::Trivial { .. })),
            "{mode:?}: {plain:#?}"
        );
    }
}

/// A probe that follows paths (`probe`, "Several paths") is asked along both paths of that step:
/// the step from `wrap(X)` at depth 0 splits the root into the `Trivial` leaf's path, which ends
/// there, and the `fallback` successor's, on which both points of `fallback` are asked; a probe
/// with one history leaves the result as it is.
#[test]
fn a_successor_beside_the_leaf_of_its_steps_undefined_instances_is_two_followed_paths() {
    #[derive(Debug, PartialEq)]
    enum Told {
        Point(u64, StopSide, u64),
        Fork(u64, u64),
        Split(u64, u64, Vec<u64>),
        Ended(u64, u64, bool),
    }
    struct Recorder(Vec<Told>);
    impl Probe for Recorder {
        fn observe(&mut self, point: &ProbeArrival<'_>) -> ProbeDecision {
            self.0.push(Told::Point(
                point.path().index(),
                point.side(),
                point.depth(),
            ));
            ProbeDecision::Continue
        }

        fn ended(&mut self, leaf: &ProbeLeaf<'_>) {
            let trivial = matches!(leaf.halt(), HaltReason::Trivial { .. });
            self.0
                .push(Told::Ended(leaf.path().index(), leaf.depth(), trivial));
        }

        fn follows_paths(&self) -> bool {
            true
        }

        fn fork(&mut self, from: ProbePath, into: ProbePath) {
            self.0.push(Told::Fork(from.index(), into.index()));
        }

        fn split(&mut self, path: ProbePath, depth: u64, into: &[ProbePath]) {
            let into = into.iter().map(|path| path.index()).collect();
            self.0.push(Told::Split(path.index(), depth, into));
        }
    }
    let definition = symbolic_trivial_definition(true);
    let solver = indeterminate_sat_solver();
    let fallback: BTreeSet<String> = ["fallback".to_owned()].into();
    for mode in [ExecutionMode::All, ExecutionMode::Any] {
        let options = ExecutionOptions {
            mode,
            probe_rules: ProbeRules {
                before: fallback.clone(),
                after: fallback.clone(),
            },
            ..ExecutionOptions::default()
        };
        let mut probe = Recorder(Vec::new());
        let probed = execute_with_probe(
            &definition,
            symbolic_subject(&definition),
            options.clone(),
            &solver,
            None,
            None,
            &mut probe,
        )
        .unwrap();
        let plain =
            execute_with_solver(&definition, symbolic_subject(&definition), options, &solver);
        assert_eq!(probed, plain, "{mode:?}");
        let [
            Told::Fork(0, 1),
            Told::Fork(0, 2),
            Told::Split(0, 0, into),
            rest @ ..,
        ] = probe.0.as_slice()
        else {
            panic!("{mode:?}: {:?}", probe.0);
        };
        assert_eq!(into, &[1, 2], "{mode:?}");
        // The leaf is the expansion's, so its path is the first; the successor's points are
        // asked on the other once it is expanded.
        assert_eq!(rest[0], Told::Ended(1, 0, true), "{mode:?}: {rest:?}");
        assert_eq!(
            rest[1..3],
            [
                Told::Point(2, StopSide::Before, 0),
                Told::Point(2, StopSide::After, 1)
            ],
            "{mode:?}: {rest:?}"
        );
    }
}

#[test]
fn a_mixed_group_keeps_its_trivial_sub_case_visible() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                \and{SortC{}}(done{}(\dv{SortS{}}("discarded")), \bottom{SortC{}}())
            ) [label{}("trivial")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("survivor"))
            ) [label{}("survivor")]
            "#,
    );
    let initial = subject(&definition, "value");
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: None,
        trivial,
        ..
    } = rewrite_step(&definition, &initial, &mut fresh)
    else {
        panic!("a mixed group must retain its bottom sub-case");
    };
    assert_eq!(branches.len(), 1);
    assert_eq!(trivial.len(), 1);
    assert_eq!(trivial[0].rule_id, "trivial");
    assert_eq!(trivial[0].before, initial);
    // The unconditional survivor takes every instance to a defined successor, so it alone empties
    // the group remainder (`remainder: None` above) and leaves no instance undefined. The trivial
    // rule's own sub-case (the whole subject, with an empty complement) is rewrite-internal and is
    // checked by `rewrite::apply::tests::a_mixed_group_trivial_entry_covers_the_whole_subject`.
    assert_eq!(trivial[0].undefined, Predicate::False);

    let execution = execute(&definition, initial, ExecutionOptions::default());
    let [leaf] = execution.leaves.as_slice() else {
        panic!("the survivor covers the trivial sub-case: {execution:#?}");
    };
    assert_eq!(written_value(&leaf.pattern.term), Some("survivor"));
}

#[test]
fn sequential_mode_narrows_by_trivial_rules() {
    let definition = symbolic_trivial_definition(true);
    let initial = symbolic_subject(&definition);
    let solver = indeterminate_sat_solver();
    let mut fresh = FreshCounter::default();

    // As in the all-path step: the trivial sub-case blocks the fallback on
    // `rule-blocks-with-undefined-result`'s default, taken in a default-mode scope.
    let _scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    let RewriteResult::Branch {
        branches,
        remainder: None,
        trivial,
        ..
    } = rewrite_step_sequential_with_solver(&definition, &initial, &mut fresh, &solver)
    else {
        panic!("sequential rewriting must expose and exclude the trivial sub-case");
    };
    assert_eq!(trivial.len(), 1);
    let [branch] = branches.as_slice() else {
        panic!("the fallback should cover only the trivial rule's complement");
    };
    assert_eq!(written_value(&branch.pattern.term), Some("20"));
    // The trivial rule is alone in its priority, so its undefined instances are its whole
    // sub-case, and the fallback is offered exactly their complement.
    assert!(
        branch
            .pattern
            .constraints
            .contains(&Predicate::Not(Arc::new(trivial[0].undefined.clone())))
    );
}

#[test]
fn trivial_only_sequence_with_a_satisfiable_remainder_is_not_bottom() {
    let definition = symbolic_trivial_definition(false);
    let initial = symbolic_subject(&definition);
    let solver = indeterminate_sat_solver();
    let mut fresh = FreshCounter::default();

    // The trivial sub-case depends on `rule-blocks-with-undefined-result`
    // (kk:t03-applied-rule-blocks): under `undefined-rhs-does-not-block` no rule applies to its
    // instances, which are final. A default-mode scope takes `applied-blocks`.
    let _scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        trivial,
        ..
    } = rewrite_step_sequential_with_solver(&definition, &initial, &mut fresh, &solver)
    else {
        panic!("the uncovered symbolic remainder must remain live");
    };
    assert!(branches.is_empty());
    assert_eq!(trivial.len(), 1);
    assert!(
        remainder
            .pattern
            .constraints
            .contains(&Predicate::Not(Arc::new(trivial[0].undefined.clone())))
    );
}

#[test]
fn reports_vacuous_execution_paths() {
    let definition = definition("");
    let subject = Pattern {
        term: internal_term(&definition, r#"wrap{}(\dv{SortS{}}("start"))"#),
        constraints: vec![Predicate::False],
    };
    let mut fresh = FreshCounter::default();

    assert_eq!(
        rewrite_step(&definition, &subject, &mut fresh),
        RewriteResult::Vacuous(subject.clone())
    );
    let execution = execute(&definition, subject, ExecutionOptions::default());
    assert!(matches!(
        execution.leaves.as_slice(),
        [ExecutionLeaf {
            depth: 0,
            halt_reason: HaltReason::Vacuous {
                depth: 0,
                rule_id: None,
                label: None,
                constraint: Predicate::False,
                contradicted_total: None,
            },
            ..
        }]
    ));
}

/// The initial state's contradiction, exposed only by its input substitution, does not prevent
/// the first rewrite attempt; the step's successor then has no instance, and neither has the
/// state it was taken from: one `Vacuous` leaf at the successor's depth, naming no rule, since
/// nothing applied to an instance.
#[test]
fn input_substitution_contradictions_are_checked_after_the_first_rewrite_attempt() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol b{}() : SortState{} [constructor{}()]
                symbol d{}() : SortState{} [constructor{}()]
                hooked-symbol intEq{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq")]
                hooked-symbol intNe{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ne")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(b{}(), \top{SortState{}}()),
                    d{}()
                ) [label{}("step")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let pattern = |state: &str| {
        let syntax = parse_pattern(&format!(
            r#"\and{{SortState{{}}}}(
                    {state}{{}}(),
                    \and{{SortState{{}}}}(
                        \equals{{SortBool{{}}, SortState{{}}}}(
                            intEq{{}}(N:SortInt{{}}, \dv{{SortInt{{}}}}("0")),
                            \dv{{SortBool{{}}}}("true")
                        ),
                        \equals{{SortBool{{}}, SortState{{}}}}(
                            intNe{{}}(N:SortInt{{}}, \dv{{SortInt{{}}}}("0")),
                            \dv{{SortBool{{}}}}("true")
                        )
                    )
                )"#
        ))
        .unwrap();
        definition
            .admit_unverified(&syntax, &[])
            .internalize_pattern()
            .unwrap()
    };

    let rewritten = execute(&definition, pattern("b"), ExecutionOptions::default());
    let stuck = execute(&definition, pattern("d"), ExecutionOptions::default());

    assert!(
        matches!(
            rewritten.leaves.as_slice(),
            [ExecutionLeaf {
                pattern: Pattern { term, constraints },
                depth: 1,
                halt_reason: HaltReason::Vacuous {
                    depth: 1,
                    rule_id: None,
                    label: None,
                    constraint,
                    contradicted_total: None,
                },
                ..
            }] if term == &internal_term(&definition, "d{}()")
                && matches!(constraint, Predicate::And(predicates)
                    if predicates.iter().any(|predicate| matches!(predicate, Predicate::False)))
                && constraints.iter().any(|predicate| matches!(predicate, Predicate::False))
        ),
        "{rewritten:#?}"
    );
    assert!(matches!(
        stuck.leaves.as_slice(),
        [ExecutionLeaf {
            depth: 0,
            halt_reason: HaltReason::Vacuous {
                depth: 0,
                rule_id: None,
                label: None,
                ..
            },
            ..
        }]
    ));
}

fn symbolic_remainder_definition(rules: &str) -> BackendDefinition {
    let source = r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortC{} []
                symbol wrap{}(SortInt{}) : SortC{}
                    [constructor{}(), functional{}(), injective{}()]
                symbol done{}(SortInt{}) : SortC{}
                    [constructor{}(), functional{}(), injective{}()]
                symbol pair{}(SortInt{}, SortInt{}) : SortC{}
                    [constructor{}(), functional{}(), injective{}()]
                symbol partial{}(SortInt{}) : SortInt{} [function{}()]
                symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), smt-hook{}("<")]
                $RULES
            endmodule []"#
        .replace("$RULES", rules);
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

fn symbolic_subject(definition: &BackendDefinition) -> Pattern {
    Pattern {
        term: definition
            .admit_unverified(&parse_pattern("wrap{}(X:SortInt{})").unwrap(), &[])
            .internalize_term()
            .unwrap(),
        constraints: Vec::new(),
    }
}

#[cfg(feature = "z3")]
fn be08_s0_definition() -> BackendDefinition {
    symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("-1"))
            ) [label{}("negative"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(\dv{SortInt{}}("0"), X:SortInt{}),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("1"))
            ) [label{}("positive"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
                done{}(\dv{SortInt{}}("2"))
            ) [label{}("zero-a"), priority{}("50")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
                done{}(\dv{SortInt{}}("3"))
            ) [label{}("zero-b"), priority{}("50")]
            "#,
    )
}

#[cfg(feature = "z3")]
fn be08_s1_definition() -> BackendDefinition {
    let mut rules = String::new();
    for index in 0..8 {
        rules.push_str(&format!(
            r#"
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(
                    wrap{{}}(X:SortInt{{}}),
                    \equals{{SortBool{{}}, SortC{{}}}}(
                        lt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")),
                        \dv{{SortBool{{}}}}("true")
                    )
                ),
                done{{}}(\dv{{SortInt{{}}}}("{}"))
            ) [label{{}}("be08-symbolic-{index}"), priority{{}}("{}")]
            "#,
            100 + index,
            10 + index * 10,
        ));
    }
    rules.push_str(
        r#"
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
            done{}(\dv{SortInt{}}("200"))
        ) [label{}("be08-fallback-a"), priority{}("90")]
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
            done{}(\dv{SortInt{}}("201"))
        ) [label{}("be08-fallback-b"), priority{}("90")]
        "#,
    );
    symbolic_remainder_definition(&rules)
}

/// The BE08 fixtures' definition. `dead` is declared `total` and its lemma's result is
/// `\bottom`, so a step whose result applies it observes a contradicted claim: the captures of
/// such steps hold its records, on the leaves that rest on them and on the result's list.
///
/// `SortString` is hooked `STRING.String`: its literals are the strings `IO.logString` writes.
fn be08_portable_definition(rules: &str) -> BackendDefinition {
    let source = r#"[]
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            sort SortIOError{} []
            sort SortIOInt{} []
            sort SortK{} []
            symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
            symbol Lbl'Hash'EOF{}() : SortIOError{} [constructor{}(), total{}()]
            symbol state{}(SortInt{}) : SortK{} [constructor{}(), total{}(), injective{}()]
            symbol dotk{}() : SortK{} [constructor{}(), total{}()]
            symbol done{}() : SortK{} [constructor{}(), total{}()]
            symbol tag{}(SortInt{}) : SortK{} [constructor{}(), total{}(), injective{}()]
            symbol held{}(SortK{}) : SortK{} [constructor{}(), total{}(), injective{}()]
            symbol dead{}(SortK{}) : SortK{} [function{}(), total{}()]
            symbol expand{}(SortK{}) : SortK{} [function{}(), total{}()]
            symbol opaque{}() : SortBool{} [function{}(), total{}(), no-evaluators{}()]
            symbol isIOInt{}(SortIOInt{}) : SortBool{}
                [function{}(), total{}(), no-evaluators{}()]
            symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), smt-hook{}("<")]
            hooked-symbol getc{}(SortInt{}) : SortIOInt{}
                [function{}(), total{}(), hook{}("IO.getc")]
            hooked-symbol log{}(SortString{}) : SortK{}
                [function{}(), hook{}("IO.logString")]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortK{}, R}(
                    dead{}(X:SortK{}),
                    \and{SortK{}}(X:SortK{}, \bottom{SortK{}}())
                )
            ) [label{}("dead"), simplification{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortK{}, R}(
                    expand{}(X:SortK{}),
                    \and{SortK{}}(expand{}(expand{}(X:SortK{})), \top{SortK{}}())
                )
            ) [label{}("expand"), simplification{}()]
            $RULES
        endmodule []"#
        .replace("$RULES", rules);
    let syntax = parse_definition(&source).expect("BE08 portable definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("BE08 portable definition should internalize")
}

fn be08_portable_subject(definition: &BackendDefinition) -> Pattern {
    definition
        .admit_unverified(&parse_pattern("state{}(X:SortInt{})").unwrap(), &[])
        .internalize_pattern()
        .unwrap()
}

fn be08_stopped_options() -> ExecutionOptions {
    ExecutionOptions {
        branch_mode: ExecutionBranchMode::StopAtBranch,
        ..ExecutionOptions::default()
    }
}

fn be08_indeterminate_solver(sat_answers: usize, validity_answers: usize) -> ScriptedSolver {
    ScriptedSolver::new(
        (0..sat_answers).map(|_| Ok(Satisfiability::Sat)),
        (0..validity_answers).map(|_| Ok(Validity::Contingent)),
    )
}

/// The domain value `term` is, bare or under a fixture's unary constructor `done`.
fn written_value(term: &Term) -> Option<&str> {
    let term = match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } if symbol.name.as_ref() == "done" && arguments.len() == 1 => &arguments[0],
        _ => term,
    };
    match term.kind() {
        TermKind::DomainValue { value, .. } => value.as_utf8().ok(),
        _ => None,
    }
}

fn rewritten_value(result: RewriteResult) -> String {
    let RewriteResult::Finished(applied) = result else {
        panic!("expected finished rewrite, found {result:?}");
    };
    let Some(value) = written_value(&applied.pattern.term) else {
        panic!("expected domain value, found {:?}", applied.pattern.term);
    };
    value.to_owned()
}

#[test]
fn tries_priority_groups_in_ascending_numeric_order() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("zero")), \top{SortC{}}()),
                done{}(\dv{SortS{}}("high"))
            ) [label{}("high"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("low"))
            ) [label{}("low"), priority{}("50")]
            "#,
    );
    let mut fresh = FreshCounter::default();

    assert_eq!(
        rewritten_value(rewrite_step(
            &definition,
            &subject(&definition, "zero"),
            &mut fresh,
        )),
        "high"
    );
    assert_eq!(
        rewritten_value(rewrite_step(
            &definition,
            &subject(&definition, "one"),
            &mut fresh,
        )),
        "low"
    );
}

#[test]
fn applies_rules_with_top_level_alias_binders() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    \and{SortC{}}(wrap{}(X:SortS{}), Whole:SortC{}),
                    \top{SortC{}}()
                ),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("aliased")]
            "#,
    );
    let mut fresh = FreshCounter::default();

    assert_eq!(
        rewritten_value(rewrite_step(
            &definition,
            &subject(&definition, "value"),
            &mut fresh,
        )),
        "done"
    );
}

#[test]
fn retries_function_pattern_remainders_after_simplification() {
    let definition = definition(
        r#"
            symbol identity{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    identity{}(X:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("identity"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(identity{}(X:SortS{})),
                    \top{SortC{}}()
                ),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("function-pattern")]
            "#,
    );
    let mut fresh = FreshCounter::default();

    assert_eq!(
        rewritten_value(rewrite_step(
            &definition,
            &subject(&definition, "value"),
            &mut fresh,
        )),
        "done"
    );
}

#[test]
fn simplifies_configuration_functions_after_partial_matching() {
    let definition = definition(
        r#"
            symbol pair{}(SortS{}, SortS{}) : SortC{}
                [constructor{}(), functional{}(), injective{}()]
            symbol identity{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    identity{}(X:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("identity"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    pair{}(X:SortS{}, X:SortS{}),
                    \top{SortC{}}()
                ),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("repeated-variable")]
            "#,
    );
    let value = r#"\dv{SortS{}}("value")"#;
    let pattern = Pattern {
        term: internal_term(
            &definition,
            &format!("pair{{}}({value}, identity{{}}({value}))"),
        ),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    assert_eq!(
        rewritten_value(rewrite_step(&definition, &pattern, &mut fresh)),
        "done"
    );
}

#[cfg(feature = "z3")]
#[test]
fn narrows_configuration_variables_from_repeated_rule_variables() {
    let definition = definition(
        r#"
            sort SortTerm{} []
            symbol pair{}(SortTerm{}, SortTerm{}) : SortTerm{} [constructor{}()]
            symbol arrow{}(SortTerm{}, SortTerm{}) : SortTerm{} [constructor{}()]
            symbol finished{}() : SortTerm{} [constructor{}()]
            axiom{} \rewrites{SortTerm{}}(
                \and{SortTerm{}}(
                    pair{}(T:SortTerm{}, T:SortTerm{}),
                    \top{SortTerm{}}()
                ),
                finished{}()
            ) [label{}("repeated-variable")]
            "#,
    );
    let configuration = Pattern {
        term: internal_term(
            &definition,
            "pair{}(X:SortTerm{}, arrow{}(Y:SortTerm{}, Z:SortTerm{}))",
        ),
        constraints: Vec::new(),
    };
    let expected_variable = internal_term(&definition, "X:SortTerm{}");
    let expected_value = internal_term(&definition, "arrow{}(Y:SortTerm{}, Z:SortTerm{})");
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch { branches, .. } =
        rewrite_step_with_solver(&definition, &configuration, &mut fresh, &solver)
    else {
        panic!("repeated-variable unification should narrow the configuration");
    };
    let [applied] = branches.as_slice() else {
        panic!("expected one narrowed application, found {branches:?}");
    };
    assert!(matches!(
        applied.pattern.term.kind(),
        TermKind::Application { symbol, .. } if symbol.name.as_ref() == "finished"
    ));
    assert!(
        applied
            .pattern
            .constraints
            .contains(&Predicate::Equals(expected_variable, expected_value,))
    );
}

#[cfg(feature = "z3")]
#[test]
fn retains_conditions_from_configuration_function_simplification() {
    let definition = definition(
        r#"
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            sort SortPair{} []
            symbol pair{}(SortS{}, SortS{}) : SortPair{} [constructor{}()]
            symbol finished{}() : SortPair{} [constructor{}()]
            symbol constrained{}(SortS{}) : SortS{} [function{}(), total{}()]
            symbol predicate{}(SortS{}) : SortBool{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    constrained{}(X:SortS{}),
                    \and{SortS{}}(
                        X:SortS{},
                        \equals{SortBool{}, SortS{}}(
                            predicate{}(X:SortS{}),
                            \dv{SortBool{}}("true")
                        )
                    )
                )
            ) [label{}("constrained"), simplification{}()]
            axiom{} \rewrites{SortPair{}}(
                \and{SortPair{}}(
                    pair{}(X:SortS{}, X:SortS{}),
                    \top{SortPair{}}()
                ),
                finished{}()
            ) [label{}("repeated-variable")]
            "#,
    );
    let value = r#"\dv{SortS{}}("value")"#;
    let pattern = Pattern {
        term: internal_term(
            &definition,
            &format!("pair{{}}({value}, constrained{{}}({value}))"),
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(_),
        ..
    } = rewrite_step_with_solver(&definition, &pattern, &mut fresh, &solver)
    else {
        panic!("a constrained simplification should retain applied and remainder branches");
    };
    let [branch] = branches.as_slice() else {
        panic!("expected one constrained rewrite branch, found {branches:?}");
    };
    assert_eq!(
        branch.pattern.term,
        internal_term(&definition, "finished{}()")
    );
    assert!(matches!(
        branch.pattern.constraints.as_slice(),
        [Predicate::Term(..)]
    ));
}

#[test]
fn unresolved_function_equality_requires_an_smt_solver() {
    let definition = unresolved_function_rewrite_definition();
    let term = definition
        .admit_unverified(
            &parse_pattern(r#"wrap{}(\dv{SortBool{}}("true"))"#).unwrap(),
            &[],
        )
        .internalize_term()
        .unwrap();
    let mut fresh = FreshCounter::default();

    assert!(matches!(
        rewrite_step(
            &definition,
            &Pattern {
                term,
                constraints: Vec::new(),
            },
            &mut fresh,
        ),
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::Smt {
                error: SmtError::Unavailable,
                ..
            },
            ..
        }
    ));
}

#[test]
fn rigid_no_evaluators_equality_reports_smt_indeterminacy_without_a_solver() {
    let definition = rigid_no_evaluators_rewrite_definition();
    let pattern = Pattern {
        term: internal_term(&definition, "state{}(opaque{}(N:SortInt{}))"),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    assert!(matches!(
        rewrite_step(&definition, &pattern, &mut fresh),
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::Smt {
                error: SmtError::Unavailable,
                ..
            },
            ..
        }
    ));
}

#[test]
fn rigid_no_evaluators_equality_is_an_applied_and_complementary_condition() {
    let definition = rigid_no_evaluators_rewrite_definition();
    let pattern = Pattern {
        term: internal_term(&definition, "state{}(opaque{}(N:SortInt{}))"),
        constraints: Vec::new(),
    };
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &pattern, &mut fresh, &solver)
    else {
        panic!("the rigid/function pair should narrow into a branch and remainder");
    };
    let [applied] = branches.as_slice() else {
        panic!("expected one conditional application, found {branches:?}");
    };
    assert_eq!(applied.pattern.term, internal_term(&definition, "done{}()"));
    let [condition @ Predicate::Equals(left, right)] = applied.pattern.constraints.as_slice()
    else {
        panic!("expected the function equality on the applied branch");
    };
    assert_eq!(left, &internal_term(&definition, r#"\dv{SortInt{}}("0")"#));
    assert_eq!(right, &internal_term(&definition, "opaque{}(N:SortInt{})"));
    assert_eq!(
        remainder.pattern.constraints,
        vec![Predicate::Not(Arc::new(condition.clone()))]
    );

    let mut fresh = FreshCounter::default();
    assert!(matches!(
        rewrite_step_with_solver(&definition, &remainder.pattern, &mut fresh, &solver),
        RewriteResult::Stuck(_)
    ));
}

#[test]
fn solver_refutes_a_rigid_no_evaluators_function_equality() {
    let definition = rigid_no_evaluators_rewrite_definition();
    let pattern = Pattern {
        term: internal_term(&definition, "state{}(opaque{}(N:SortInt{}))"),
        constraints: Vec::new(),
    };
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Unsat),
        validity: Ok(Validity::Contingent),
    };
    let mut fresh = FreshCounter::default();

    assert!(matches!(
        rewrite_step_with_solver(&definition, &pattern, &mut fresh, &solver),
        RewriteResult::Stuck(_)
    ));
}

#[cfg(feature = "z3")]
#[test]
fn retains_unresolved_function_equality_as_a_branch_condition() {
    let definition = unresolved_function_rewrite_definition();
    let term = internal_term(&definition, r#"wrap{}(\dv{SortBool{}}("true"))"#);
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let result = rewrite_step_with_solver(
        &definition,
        &Pattern {
            term,
            constraints: Vec::new(),
        },
        &mut fresh,
        &solver,
    );
    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = result
    else {
        panic!("functional equality should produce applied and complementary branches: {result:?}");
    };
    let [branch] = branches.as_slice() else {
        panic!("expected one conditional function match, found {branches:?}");
    };
    // t493 unique-output: a declared function's injective licenses no decomposition, so the
    // equality through wrap is kept unsplit.
    let [condition @ Predicate::Equals(left, right)] = branch.pattern.constraints.as_slice() else {
        panic!(
            "expected one unsplit function equality, found {:?}; remainder {:?}",
            branch.pattern.constraints, remainder.pattern.constraints
        );
    };
    assert_eq!(
        right,
        &internal_term(&definition, r#"wrap{}(\dv{SortBool{}}("true"))"#)
    );
    let fresh_variables = condition.free_variables();
    let mut fresh_variables = fresh_variables.iter();
    let fresh_variable = fresh_variables
        .next()
        .expect("the unbound rule argument should be freshened");
    assert!(fresh_variables.next().is_none());
    assert!(fresh_variable.name.starts_with("Ex#X"));
    let TermKind::Application {
        symbol: wrap,
        arguments: wrapped,
        ..
    } = left.kind()
    else {
        panic!("expected wrap(not(..)) on the left, found {left:?}");
    };
    assert_eq!(wrap.name.as_ref(), "wrap");
    let [negated] = &wrapped[..] else {
        panic!("wrap takes one argument, found {wrapped:?}");
    };
    assert!(matches!(
        negated.kind(),
        TermKind::Application { symbol, arguments, .. }
            if symbol.name.as_ref() == "not"
                && matches!(&arguments[..], [argument]
                    if matches!(argument.kind(), TermKind::Variable(variable)
                        if variable == fresh_variable))
    ));
    assert!(matches!(
        remainder.pattern.constraints.as_slice(),
        [Predicate::Not(inner)]
            if matches!(inner.as_ref(), Predicate::Exists(variable, quantified)
                if variable == fresh_variable && quantified.as_ref() == condition)
    ));
}

#[test]
fn simplifies_rule_conditions_with_backend_equations_before_rewriting() {
    let definition = definition(
        r#"
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            symbol isZero{}(SortS{}) : SortBool{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortBool{}, R}(
                    isZero{}(\dv{SortS{}}("zero")),
                    \and{SortBool{}}(
                        \dv{SortBool{}}("true"),
                        \top{SortBool{}}()
                    )
                )
            ) [label{}("zero-is-zero"), simplification{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortBool{}, R}(
                    isZero{}(\dv{SortS{}}("one")),
                    \and{SortBool{}}(
                        \dv{SortBool{}}("false"),
                        \top{SortBool{}}()
                    )
                )
            ) [label{}("one-is-not-zero"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \equals{SortBool{}, SortC{}}(
                        isZero{}(X:SortS{}),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortS{}}("high"))
            ) [label{}("conditional"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("fallback"))
            ) [label{}("fallback"), priority{}("50")]
            "#,
    );
    let mut fresh = FreshCounter::default();

    assert_eq!(
        rewritten_value(rewrite_step(
            &definition,
            &subject(&definition, "zero"),
            &mut fresh,
        )),
        "high"
    );
    assert_eq!(
        rewritten_value(rewrite_step(
            &definition,
            &subject(&definition, "one"),
            &mut fresh,
        )),
        "fallback"
    );
}

#[test]
fn aborts_before_lower_priorities_when_requires_are_unknown() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("zero"))
                ),
                done{}(\dv{SortS{}}("conditional"))
            ) [label{}("conditional"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("fallback"))
            ) [label{}("fallback"), priority{}("50")]
            "#,
    );
    let syntax = parse_pattern("wrap{}(Y:SortS{})").unwrap();
    let pattern = Pattern {
        term: definition
            .admit_unverified(&syntax, &[])
            .internalize_term()
            .unwrap(),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    assert!(matches!(
        rewrite_step(&definition, &pattern, &mut fresh),
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::Requires { rule_id, .. },
            ..
        } if rule_id == "conditional"
    ));
}

/// GAP K40 (review fix): a rewrite rule holding a free set variable its left-hand-side term does
/// not bind is refused at load, naming the variable as the definition spells it, wherever the
/// variable is: the right-hand-side term, a disjunct's term or `ensures`, the right-hand side's
/// predicates, the `ensures`, or only the `requires`. The match binds a left-hand-side set
/// variable to a subterm of the state, one element; an unbound one would be minted into the
/// state as a fresh free set variable, which denotes any set of elements, while the simplifier
/// and the solver read each term as denoting at most one. A set variable the left-hand side
/// binds, and an unbound element variable, still load.
#[test]
fn a_rewrite_rule_with_an_unbound_set_variable_is_refused_at_load() {
    use k_rust_backend::{definition::DefinitionError, rule::RulePatternError};

    let zero = |variable: &str| {
        format!(
            r#"\equals{{SortS{{}}, SortS{{}}}}({variable}:SortS{{}}, \dv{{SortS{{}}}}("zero"))"#
        )
    };
    let and = |left: &str, right: &str| format!(r#"\and{{SortS{{}}}}({left}, {right})"#);
    let lhs = and(r#"wrap{}(X:SortS{})"#, r#"\top{SortS{}}()"#);
    let wrapped = |variable: &str| format!(r#"wrap{{}}({variable}:SortS{{}})"#);
    let cases = [
        // The right-hand-side term.
        (lhs.clone(), wrapped("@Y"), Some("@Y")),
        // A disjunct's term, and a disjunct's `ensures`.
        (
            lhs.clone(),
            format!(r#"\or{{SortS{{}}}}({}, {})"#, wrapped("X"), wrapped("@Y")),
            Some("@Y"),
        ),
        (
            lhs.clone(),
            format!(
                r#"\or{{SortS{{}}}}({}, {})"#,
                wrapped("X"),
                and(&wrapped("X"), &zero("@Y"))
            ),
            Some("@Y"),
        ),
        // The `ensures`.
        (lhs.clone(), and(&wrapped("X"), &zero("@Y")), Some("@Y")),
        // Only the `requires`.
        (
            and(r#"wrap{}(X:SortS{})"#, &zero("@Y")),
            wrapped("X"),
            Some("@Y"),
        ),
        // Bound by the left-hand side, or an element variable: loaded.
        (
            and(r#"wrap{}(@X:SortS{})"#, r#"\top{SortS{}}()"#),
            and(&wrapped("@X"), &zero("@X")),
            None,
        ),
        (lhs.clone(), and(&wrapped("Y"), &zero("Y")), None),
    ];
    for (lhs, rhs, refused) in cases {
        let source = format!(
            r#"[]
            module MAIN
                sort SortS{{}} [hasDomainValues{{}}()]
                symbol wrap{{}}(SortS{{}}) : SortS{{}}
                    [function{{}}(), total{{}}(), injective{{}}(), no-evaluators{{}}()]
                axiom{{}} \rewrites{{SortS{{}}}}({lhs}, {rhs}) [label{{}}("mint")]
            endmodule []"#
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        match (BackendDefinition::internalize(&syntax, "MAIN"), refused) {
            (Ok(_), None) => {}
            (
                Err(DefinitionError::RulePattern(RulePatternError::UnboundSetVariable {
                    variable,
                    axiom,
                    ..
                })),
                Some(refused),
            ) => {
                assert_eq!(variable, refused, "{rhs}");
                assert!(axiom.contains("mint"), "{axiom}");
            }
            (other, _) => panic!("{lhs} => {rhs}: {:?}", other.err()),
        }
    }
}

#[test]
fn element_variable_bindings_to_set_patterns_do_not_rewrite() {
    // `wrap(I) => pair(I, I)` is an axiom for every element `I`; instantiating it at the set
    // variable `@Y` is not justified, so the step is indeterminate rather than a rewrite.
    let definition = definition(
        r#"
            symbol pair{}(SortS{}, SortS{}) : SortC{}
                [constructor{}(), functional{}(), injective{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(I:SortS{}), \top{SortC{}}()),
                pair{}(I:SortS{}, I:SortS{})
            ) [label{}("duplicate")]
            "#,
    );
    let mut fresh = FreshCounter::default();

    // No request holds a set variable (GAP K40), so the subject is built: a library caller may
    // build one, though no rewrite rule may introduce one (it is refused at load).
    let sort = Sort::simple("SortS");
    let set_subject = Pattern {
        term: substitute(
            &internal_term(&definition, "wrap{}(Y:SortS{})"),
            &Substitution::from([(
                Variable::new("Y", sort),
                Term::variable(Variable::set("@Y", sort)),
            )]),
        ),
        constraints: Vec::new(),
    };
    assert!(matches!(
        rewrite_step(&definition, &set_subject, &mut fresh),
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::Match { rule_id, remainder, .. },
            ..
        } if rule_id == "duplicate" && remainder.is_empty()
    ));

    let element_subject = Pattern {
        term: internal_term(&definition, "wrap{}(X:SortS{})"),
        constraints: Vec::new(),
    };
    let RewriteResult::Finished(applied) = rewrite_step(&definition, &element_subject, &mut fresh)
    else {
        panic!("an element variable subject should rewrite");
    };
    assert_eq!(
        applied.pattern.term,
        internal_term(&definition, "pair{}(X:SortS{}, X:SortS{})")
    );
}

#[test]
fn untranslatable_requires_is_an_smt_indeterminate_leaf() {
    // A `requires` the SMT encoding cannot pose is still a constraint of the rule instance,
    // so the attempt is indeterminate and the leaf names the encoding limit, not a failure.
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("zero"))
                ),
                done{}(\dv{SortS{}}("conditional"))
            ) [label{}("conditional"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("fallback"))
            ) [label{}("fallback"), priority{}("50")]
            "#,
    );
    let pattern = Pattern {
        term: internal_term(&definition, "wrap{}(Y:SortS{})"),
        constraints: Vec::new(),
    };
    let untranslatable = TranslationError::MayDenoteSeveral(internal_term(
        &definition,
        r"\and{SortS{}}(Y:SortS{}, Z:SortS{})",
    ));
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Err(SmtError::Translation(untranslatable.clone())),
    };
    let mut fresh = FreshCounter::default();

    assert!(matches!(
        rewrite_step_with_solver(&definition, &pattern, &mut fresh, &solver),
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::Smt {
                rule_id,
                error: SmtError::Translation(error),
            },
            ..
        } if rule_id == "conditional" && error == untranslatable
    ));
}

/// The rewriter's leaf for one solver verdict.
enum VerdictLeaf {
    /// The step rewrites and its successor carries exactly these constraints. A carried
    /// condition leaves at most one trivial entry, of the same rule, undefined exactly where the
    /// carried condition fails.
    Finished(Vec<Predicate>),
    /// The step is trivial on the pre-step pattern.
    Trivial,
    /// The step is an `IndeterminateReason::Smt` leaf naming this error.
    Smt(SmtError),
}

/// Every verdict of a solver over one rewrite step on `subject`, as the rewriter's leaf.
fn assert_solver_verdicts(
    definition: &BackendDefinition,
    subject: &Pattern,
    verdicts: &[(Result<Validity, SmtError>, VerdictLeaf)],
) {
    for (validity, expected) in verdicts {
        let solver = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: validity.clone(),
        };
        let mut fresh = FreshCounter::default();
        // An undefined sub-case the verdict leaves depends on `rule-blocks-with-undefined-result`
        // (kk:t03-applied-rule-blocks: its instances are final under
        // `undefined-rhs-does-not-block`), which a step takes, as `applied-blocks`, only in a
        // default-mode scope.
        let scope = k_rust_backend::open_point::ReadingScope::enter(
            k_rust_backend::open_point::ReadingMode::Default,
        );
        let result = rewrite_step_with_solver(definition, subject, &mut fresh, &solver);
        drop(scope);
        match expected {
            VerdictLeaf::Finished(constraints) => {
                let (applied, trivial) = match result {
                    RewriteResult::Finished(applied) => (applied, Vec::new()),
                    RewriteResult::Branch {
                        mut branches,
                        remainder: None,
                        trivial,
                        ..
                    } if branches.len() == 1 => (branches.pop().unwrap(), trivial),
                    result => panic!("{validity:?} should rewrite, got {result:?}"),
                };
                assert_eq!(&applied.pattern.constraints, constraints, "{validity:?}");
                // The entry a carried condition leaves is the rest of the applied candidate's
                // sub-case: the same rule's, undefined exactly where the condition fails. An
                // entry refuting the whole sub-case would be undefined on all of it instead.
                assert!(
                    trivial.len() <= 1
                        && trivial.iter().all(|entry| {
                            entry.rule_id == applied.unique_id
                                && matches!(
                                    constraints.as_slice(),
                                    [carried]
                                        if entry.undefined
                                            == Predicate::Not(Arc::new(carried.clone()))
                                )
                        }),
                    "{validity:?}: {trivial:?}"
                );
                assert_eq!(
                    trivial.is_empty(),
                    constraints.is_empty(),
                    "{validity:?}: a carried condition leaves its complement as a trivial entry"
                );
            }
            VerdictLeaf::Trivial => {
                assert!(
                    matches!(result, RewriteResult::Trivial(pattern, _) if pattern == *subject),
                    "{validity:?}"
                );
            }
            VerdictLeaf::Smt(error) => {
                assert!(
                    matches!(
                        &result,
                        RewriteResult::Indeterminate {
                            reason: IndeterminateReason::Smt { error: leaf, .. },
                            ..
                        } if leaf == error
                    ),
                    "{validity:?}: {result:?}"
                );
            }
        }
    }
}

#[test]
fn rhs_definedness_obligation_verdicts_are_mapped_per_site() {
    // The obligation `\ceil(partial(X))` of the rule's right-hand side is decided under the
    // rule instance's knowledge: refuted, or inconsistent with that knowledge, means the
    // instance is empty and the step is trivial on the pre-step pattern; every verdict the
    // solver does not reach carries the obligation into the successor.
    let definition = definition(
        r#"
            symbol partial{}(SortS{}) : SortS{} [function{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                wrap{}(partial{}(X:SortS{}))
            ) [label{}("partialize")]
            "#,
    );
    let subject = Pattern {
        term: internal_term(&definition, r#"wrap{}(\dv{SortS{}}("start"))"#),
        constraints: Vec::new(),
    };
    let obligation = Predicate::Ceil(internal_term(
        &definition,
        r#"partial{}(\dv{SortS{}}("start"))"#,
    ));
    let untranslatable = TranslationError::MayDenoteSeveral(internal_term(
        &definition,
        r"\and{SortS{}}(Y:SortS{}, Z:SortS{})",
    ));

    assert_solver_verdicts(
        &definition,
        &subject,
        &[
            (Ok(Validity::Valid), VerdictLeaf::Finished(Vec::new())),
            (Ok(Validity::Refuted), VerdictLeaf::Trivial),
            (Ok(Validity::InconsistentGroundTruth), VerdictLeaf::Trivial),
            (
                Ok(Validity::Contingent),
                VerdictLeaf::Finished(vec![obligation.clone()]),
            ),
            (
                Ok(Validity::Unknown("timeout".into())),
                VerdictLeaf::Finished(vec![obligation.clone()]),
            ),
            (
                Err(SmtError::Translation(untranslatable)),
                VerdictLeaf::Finished(vec![obligation.clone()]),
            ),
            (
                Err(SmtError::Unavailable),
                VerdictLeaf::Finished(vec![obligation]),
            ),
        ],
    );
}

#[test]
fn ensures_verdicts_are_mapped_per_site_in_the_rewriter() {
    // An `ensures` is a conjunct of the successor by definition: valid, it is dropped;
    // refuted or inconsistent with the rule instance's knowledge, the step is trivial on the
    // pre-step pattern; an open implication or a missing solver carries it; a solver that
    // was asked and did not answer, or could not pose the query, is an indeterminate leaf.
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                \and{SortC{}}(
                    done{}(\dv{SortS{}}("done")),
                    \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("expected"))
                )
            ) [label{}("ensured")]
            "#,
    );
    let subject = Pattern {
        term: internal_term(&definition, "wrap{}(Z:SortS{})"),
        constraints: Vec::new(),
    };
    let ensures = Predicate::Equals(
        internal_term(&definition, "Z:SortS{}"),
        internal_term(&definition, r#"\dv{SortS{}}("expected")"#),
    );
    let untranslatable = TranslationError::MayDenoteSeveral(internal_term(
        &definition,
        r"\and{SortS{}}(Y:SortS{}, Z:SortS{})",
    ));

    assert_solver_verdicts(
        &definition,
        &subject,
        &[
            (Ok(Validity::Valid), VerdictLeaf::Finished(Vec::new())),
            (Ok(Validity::Refuted), VerdictLeaf::Trivial),
            (Ok(Validity::InconsistentGroundTruth), VerdictLeaf::Trivial),
            (
                Ok(Validity::Contingent),
                VerdictLeaf::Finished(vec![ensures.clone()]),
            ),
            (
                Err(SmtError::Unavailable),
                VerdictLeaf::Finished(vec![ensures]),
            ),
            (
                Ok(Validity::Unknown("timeout".into())),
                VerdictLeaf::Smt(SmtError::Unknown("timeout".into())),
            ),
            (
                Err(SmtError::Translation(untranslatable.clone())),
                VerdictLeaf::Smt(SmtError::Translation(untranslatable)),
            ),
        ],
    );
}

#[test]
fn false_requires_prune_a_rule_even_when_matching_is_indeterminate() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \bottom{SortC{}}()
                ),
                done{}(\dv{SortS{}}("unreachable"))
            ) [label{}("false-requires")]
            "#,
    );
    let rule = definition
        .rewrite_theory()
        .values()
        .flat_map(|groups| groups.values())
        .flatten()
        .next()
        .expect("rewrite rule should be indexed");
    let pattern = Pattern {
        term: rule.lhs.clone(),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    assert!(matches!(
        rewrite_step(&definition, &pattern, &mut fresh),
        RewriteResult::Stuck(_)
    ));
}

#[cfg(feature = "z3")]
#[test]
fn z3_proves_or_refutes_symbolic_requires_before_priority_fallback() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortC{} []
                symbol wrap{}(SortInt{}) : SortC{}
                    [constructor{}(), functional{}(), injective{}()]
                symbol done{}(SortInt{}) : SortC{}
                    [constructor{}(), functional{}(), injective{}()]
                symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), smt-hook{}("<")]
                axiom{} \rewrites{SortC{}}(
                    \and{SortC{}}(
                        wrap{}(X:SortInt{}),
                        \equals{SortBool{}, SortC{}}(
                            lt{}(X:SortInt{}, \dv{SortInt{}}("10")),
                            \dv{SortBool{}}("true")
                        )
                    ),
                    done{}(\dv{SortInt{}}("10"))
                ) [label{}("high"), priority{}("10")]
                axiom{} \rewrites{SortC{}}(
                    \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
                    done{}(\dv{SortInt{}}("20"))
                ) [label{}("fallback"), priority{}("50")]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let variable = Variable::new("Y", Sort::simple("SortInt"));
    let subject = definition
        .admit_unverified(&parse_pattern("wrap{}(Y:SortInt{})").unwrap(), &[])
        .internalize_term()
        .unwrap();
    let integer = |value: &str| Term::raw_domain_value(Sort::simple("SortInt"), value);
    let run = |value: &str| {
        let pattern = Pattern {
            term: subject.clone(),
            constraints: vec![Predicate::Equals(
                Term::variable(variable.clone()),
                integer(value),
            )],
        };
        let mut fresh = FreshCounter::default();
        rewritten_value(rewrite_step_with_solver(
            &definition,
            &pattern,
            &mut fresh,
            &solver,
        ))
    };

    assert_eq!(run("5"), "10");
    assert_eq!(run("15"), "20");
}

#[cfg(feature = "z3")]
#[test]
fn preserves_a_satisfiable_remainder_from_one_symbolic_rule() {
    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("-1"))
            ) [label{}("negative")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(
        &definition,
        &symbolic_subject(&definition),
        &mut fresh,
        &solver,
    )
    else {
        panic!("a partial symbolic rule should retain its remainder branch");
    };
    assert_eq!(branches.len(), 1);
    assert_eq!(remainder.rule_ids, ["negative"]);
    assert_eq!(remainder.pattern.term, symbolic_subject(&definition).term);
    assert!(matches!(
        remainder.pattern.constraints.as_slice(),
        [Predicate::Not(_)]
    ));
}

#[cfg(feature = "z3")]
#[test]
fn stopping_at_a_symbolic_branch_preserves_its_remainder() {
    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("-1"))
            ) [label{}("negative")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();

    let result = execute_with_solver(
        &definition,
        symbolic_subject(&definition),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
        &solver,
    );

    let [
        ExecutionLeaf {
            halt_reason:
                HaltReason::Branch {
                    branches,
                    remainder: Some(remainder),
                    ..
                },
            ..
        },
    ] = result.leaves.as_slice()
    else {
        panic!("expected an applied branch and its symbolic remainder");
    };
    assert_eq!(branches.len(), 1);
    assert_eq!(remainder.rule_ids, ["negative"]);
    assert!(matches!(
        remainder.pattern.constraints.as_slice(),
        [Predicate::Not(_)]
    ));
}

#[cfg(feature = "z3")]
#[test]
fn stopping_at_a_branch_expands_remainders_through_lower_priorities() {
    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("-1"))
            ) [label{}("negative"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(\dv{SortInt{}}("0"), X:SortInt{}),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("1"))
            ) [label{}("positive"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
                done{}(\dv{SortInt{}}("2"))
            ) [label{}("zero-a"), priority{}("50")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
                done{}(\dv{SortInt{}}("3"))
            ) [label{}("zero-b"), priority{}("50")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();

    let result = execute_with_solver(
        &definition,
        symbolic_subject(&definition),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
        &solver,
    );

    let [
        ExecutionLeaf {
            halt_reason:
                HaltReason::Branch {
                    branches,
                    remainder: None,
                    ..
                },
            ..
        },
    ] = result.leaves.as_slice()
    else {
        panic!("expected every priority branch and no uncovered remainder");
    };
    let mut labels = branches
        .iter()
        .map(|branch| branch.label.as_deref().unwrap())
        .collect::<Vec<_>>();
    labels.sort_unstable();
    assert_eq!(labels, ["negative", "positive", "zero-a", "zero-b"]);
}

/// T1 / I1, I3. Complete result and branch constraints captured at 40b5d6d214cdd833e027a814744d9f98c5e7542d.
#[cfg(feature = "z3")]
#[test]
fn cascades_a_remainder_through_every_lower_priority_group() {
    let definition = be08_s1_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let result = execute_with_solver(
        &definition,
        symbolic_subject(&definition),
        be08_stopped_options(),
        &solver,
    );

    let [
        ExecutionLeaf {
            halt_reason:
                HaltReason::Branch {
                    branches,
                    remainder: None,
                    ..
                },
            ..
        },
    ] = result.leaves.as_slice()
    else {
        panic!("expected ten complete branches and no remainder: {result:#?}");
    };
    assert_eq!(
        branches
            .iter()
            .map(|branch| branch.label.as_deref().unwrap())
            .collect::<Vec<_>>(),
        [
            "be08-fallback-a",
            "be08-fallback-b",
            "be08-symbolic-7",
            "be08-symbolic-6",
            "be08-symbolic-5",
            "be08-symbolic-4",
            "be08-symbolic-3",
            "be08-symbolic-2",
            "be08-symbolic-1",
            "be08-symbolic-0",
        ]
    );
    assert!(result.discarded.is_empty());
    assert_be08_capture(
        "T1 complete ExecutionResult",
        &result,
        "5afe122aff1fd4c90b3465e754d1ffa9dab757780cf2e4cab9e76ec5c9526f0c",
    );
}

/// T2 / I3, I4. Complete constraints captured at 40b5d6d214cdd833e027a814744d9f98c5e7542d.
#[cfg(feature = "z3")]
#[test]
fn stopped_branch_reports_lower_groups_before_the_first_productive_group() {
    let definition = be08_s0_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let result = execute_with_solver(
        &definition,
        symbolic_subject(&definition),
        be08_stopped_options(),
        &solver,
    );

    let [
        ExecutionLeaf {
            halt_reason:
                HaltReason::Branch {
                    branches,
                    remainder: None,
                    ..
                },
            ..
        },
    ] = result.leaves.as_slice()
    else {
        panic!("expected four complete branches and no remainder: {result:#?}");
    };
    assert_eq!(
        branches
            .iter()
            .map(|branch| branch.label.as_deref().unwrap())
            .collect::<Vec<_>>(),
        ["zero-a", "zero-b", "negative", "positive"]
    );
    assert!(result.discarded.is_empty());
    assert_be08_capture(
        "T2 complete ExecutionResult",
        &result,
        "3a4f58b7c4677e105815f0f4365abddbea4e0680e64391b33ac868b5486121cc",
    );
}

/// T7 / I4. Complete remainder captured at 40b5d6d214cdd833e027a814744d9f98c5e7542d.
#[cfg(feature = "z3")]
#[test]
fn cascade_keeps_the_remainder_when_lower_groups_are_stuck() {
    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("-1"))
            ) [label{}("negative"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortInt{}), \bottom{SortC{}}()),
                done{}(\dv{SortInt{}}("50"))
            ) [label{}("lower-stuck"), priority{}("50")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let result = execute_with_solver(
        &definition,
        symbolic_subject(&definition),
        be08_stopped_options(),
        &solver,
    );

    let [
        ExecutionLeaf {
            halt_reason:
                HaltReason::Branch {
                    branches,
                    remainder: Some(remainder),
                    ..
                },
            ..
        },
    ] = result.leaves.as_slice()
    else {
        panic!("expected one branch and a retained remainder: {result:#?}");
    };
    assert_eq!(branches.len(), 1);
    assert_eq!(remainder.rule_ids, ["negative"]);
    assert!(matches!(
        remainder.pattern.constraints.as_slice(),
        [Predicate::Not(_)]
    ));
    assert!(result.discarded.is_empty());
    assert_be08_capture(
        "T7 complete ExecutionResult",
        &result,
        "de0d4f982cafff1feb34f6f2815d8d09e95f761ad11bb9320d9d90f3311d03e9",
    );
}

/// Any mode returns its complete remainder without a second rewrite round.
#[cfg(feature = "z3")]
#[test]
fn any_mode_stopped_branch_uses_the_steps_remainder() {
    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("10")),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("100"))
            ) [label{}("conditional"), priority{}("10")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let result = execute_with_solver(
        &definition,
        symbolic_subject(&definition),
        ExecutionOptions {
            mode: ExecutionMode::Any,
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
        &solver,
    );

    let [
        ExecutionLeaf {
            halt_reason: HaltReason::Branch { branches, .. },
            ..
        },
    ] = result.leaves.as_slice()
    else {
        panic!("expected the Any-mode stopped branch: {result:#?}");
    };
    assert_eq!(
        branches
            .iter()
            .map(|branch| branch.label.as_deref().unwrap())
            .collect::<Vec<_>>(),
        ["conditional"]
    );
    let HaltReason::Branch {
        remainder: Some(remainder),
        ..
    } = &result.leaves[0].halt_reason
    else {
        panic!("expected the step to retain the satisfiable remainder: {result:#?}");
    };
    assert_eq!(remainder.rule_ids, ["conditional"]);
    assert_be08_capture(
        "T15 complete ExecutionResult",
        &result,
        "3b6f45ea5791d39866d8fe4916b68c19d6dc8eec48bcf7d988daee7e6bb67d32",
    );
}

/// A lower-group failure is confined to the remainder so higher-priority branches survive.
#[test]
fn later_group_simplification_error_is_reported_on_the_remainder() {
    let definition = be08_portable_definition(
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            log{}(\dv{SortString{}}("first"))
        ) [label{}("first"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            dead{}(log{}(\dv{SortString{}}("trivial")))
        ) [label{}("trivial"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    isIOInt{}(getc{}(\dv{SortInt{}}("0"))),
                    \dv{SortBool{}}("true")
                )
            ),
            done{}()
        ) [label{}("lower-error"), priority{}("50")]
        "#,
    );
    let solver = be08_indeterminate_solver(1, 5);
    let initial = be08_portable_subject(&definition);
    let result = execute_observed_with_solver(
        &definition,
        initial.clone(),
        be08_stopped_options(),
        &solver,
        &ObservationOptions::all(),
    );
    let transcript = solver.transcript.borrow().clone();

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one stopped branch leaf: {result:#?}");
    };
    assert_eq!(leaf.pattern, initial);
    let HaltReason::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = &leaf.halt_reason
    else {
        panic!("expected a branch with an indeterminate remainder: {result:#?}");
    };
    assert_eq!(branches.len(), 1, "{result:#?}");
    assert_eq!(branches[0].label.as_deref(), Some("first"));
    assert!(matches!(
        remainder.indeterminate,
        Some(UndecidedStep::Simplification(_))
    ));
    assert_eq!(result.discarded.len(), 1, "{result:#?}");
    assert_be08_capture(
        "T8 result and solver transcript",
        &(&result, &transcript),
        "84ef012769d4a9efefe1e2582d434d096e5c9ac3e72c937653f7949ee965a5bb",
    );
}

/// Cancellation during the complete step is observed at the execution boundary.
#[test]
fn cancellation_during_lower_group_work_is_observed_after_the_step() {
    let definition = be08_portable_definition(
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            log{}(\dv{SortString{}}("first"))
        ) [label{}("first"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            dead{}(log{}(\dv{SortString{}}("trivial")))
        ) [label{}("trivial"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(\dv{SortInt{}}("0"), X:SortInt{}),
                    \dv{SortBool{}}("true")
                )
            ),
            log{}(\dv{SortString{}}("lower"))
        ) [label{}("lower"), priority{}("50")]
        "#,
    );
    let token = CancellationToken::new();
    // Query four is the lower group's remainder SAT query in the 40b5d6d transcript.
    let solver = ScriptedSolver::new(
        [Ok(Satisfiability::Sat), Ok(Satisfiability::Unsat)],
        (0..3).map(|_| Ok(Validity::Contingent)),
    )
    .cancelling_at(4, token.clone());
    let result = token.scope(|| {
        execute_observed_with_solver(
            &definition,
            be08_portable_subject(&definition),
            be08_stopped_options(),
            &solver,
            &ObservationOptions::all(),
        )
    });
    let transcript = solver.transcript.borrow().clone();

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one cancelled leaf: {result:#?}");
    };
    assert_eq!(transcript.len(), 5, "{transcript:#?}");
    assert!(matches!(
        transcript.get(4),
        Some(ScriptedQuery::IsSat { .. })
    ));
    assert_be08_capture(
        "T9 result and solver transcript",
        &(&result, &transcript),
        "2f9dfcbbaab9cef4ba0f91e7c549fdcdcddefcbff4e567354ee7378259658e6c",
    );
    assert_eq!(leaf.halt_reason, HaltReason::Stopped(StopCause::Cancelled));
    assert!(result.discarded.is_empty(), "{result:#?}");
}

/// T10 / D2. The S2-P2 cascade skips the replay's indeterminate re-attempt and reaches the
/// unconditional lower group; its expected outcome follows D2 in the 40b5d6d design.
#[test]
fn cascade_continues_where_a_reattempt_would_have_been_indeterminate() {
    let definition = be08_portable_definition(
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \and{SortK{}}(
                    \equals{SortBool{}, SortK{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("5")),
                        \dv{SortBool{}}("true")
                    ),
                    \equals{SortBool{}, SortK{}}(
                        lt{}(\dv{SortInt{}}("-5"), X:SortInt{}),
                        \dv{SortBool{}}("true")
                    )
                )
            ),
            tag{}(\dv{SortInt{}}("10"))
        ) [label{}("conditional"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(state{}(X:SortInt{}), \top{SortK{}}()),
            tag{}(\dv{SortInt{}}("50"))
        ) [label{}("fallback"), priority{}("50")]
        "#,
    );
    let solver = ScriptedSolver::new(
        [Ok(Satisfiability::Sat)],
        [
            Ok(Validity::Contingent),
            Ok(Validity::Unknown("BE08 scripted unknown".into())),
            Ok(Validity::Contingent),
            Ok(Validity::Contingent),
            Ok(Validity::Contingent),
        ],
    );
    let result = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        be08_stopped_options(),
        &solver,
    );
    let transcript = solver.transcript.borrow().clone();
    assert!(solver.answers.borrow().is_empty());
    assert_eq!(solver.validity.borrow().len(), 1);

    let [
        ExecutionLeaf {
            halt_reason:
                HaltReason::Branch {
                    branches,
                    remainder: None,
                    ..
                },
            ..
        },
    ] = result.leaves.as_slice()
    else {
        panic!("expected the cascade to reach the unconditional lower group: {result:#?}");
    };
    assert!(matches!(
        transcript.as_slice(),
        [
            ScriptedQuery::CheckPredicates { .. },
            ScriptedQuery::IsSat { .. },
            ScriptedQuery::CheckPredicates { .. },
            ScriptedQuery::CheckPredicates { .. },
            ScriptedQuery::CheckPredicates { .. },
        ]
    ));
    assert_eq!(
        branches
            .iter()
            .map(|branch| branch.label.as_deref().unwrap())
            .collect::<Vec<_>>(),
        ["fallback", "conditional"]
    );
}

/// T12 / I10. Complete leaf and diagnostics captured at 40b5d6d214cdd833e027a814744d9f98c5e7542d.
#[test]
fn lower_group_budget_exhaustion_keeps_partial_successors_under_diagnostic_collection() {
    let definition = be08_portable_definition(
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            tag{}(\dv{SortInt{}}("10"))
        ) [label{}("first"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(state{}(X:SortInt{}), \top{SortK{}}()),
            expand{}(tag{}(\dv{SortInt{}}("50")))
        ) [label{}("lower-budget"), priority{}("50")]
        "#,
    );
    let solver = be08_indeterminate_solver(1, 3);
    let (result, diagnostics) = diagnostic::collect(|| {
        execute_with_solver(
            &definition,
            be08_portable_subject(&definition),
            ExecutionOptions {
                branch_mode: ExecutionBranchMode::StopAtBranch,
                max_simplification_iterations: 1,
                ..ExecutionOptions::default()
            },
            &solver,
        )
    });
    let transcript = solver.transcript.borrow().clone();
    assert!(solver.answers.borrow().is_empty());
    assert!(solver.validity.borrow().is_empty());

    assert_eq!(result.leaves.len(), 1, "{result:#?}");
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::SimplificationBudgetExhausted {
            limit: 1,
            subject: BudgetSubject::Term,
        }]
    );
    // The branch leaf is the parent state, whose own work emitted nothing; the diagnostic
    // belongs to the lower-priority candidate whose right-hand side exhausted the budget.
    let leaf = &result.leaves[0];
    assert_eq!(leaf.diagnostics, []);
    let HaltReason::Branch { branches, .. } = &leaf.halt_reason else {
        panic!("expected a branch leaf: {leaf:#?}");
    };
    let candidate_diagnostics = branches
        .iter()
        .map(|branch| (branch.label.as_deref().unwrap(), branch.diagnostics.clone()))
        .collect::<Vec<_>>();
    assert_eq!(
        candidate_diagnostics,
        [("lower-budget", diagnostics.clone()), ("first", Vec::new()),]
    );
    assert_be08_capture(
        "T12 result, diagnostics, and solver transcript",
        &(&result, &diagnostics, &transcript),
        "f77e8170db068ed156e461e85ed560353a2e7aa1cff0b78fb17eefba8df9ea24",
    );
}

/// Trivial sub-cases from every productive group remain visible to the driver.
#[test]
fn complete_step_classifies_effects_from_every_group() {
    let definition = be08_portable_definition(
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            log{}(\dv{SortString{}}("first"))
        ) [label{}("first"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            dead{}(log{}(\dv{SortString{}}("trivial")))
        ) [label{}("trivial"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(state{}(X:SortInt{}), \top{SortK{}}()),
            dead{}(log{}(\dv{SortString{}}("lower-dead")))
        ) [label{}("lower-dead"), priority{}("50")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(state{}(X:SortInt{}), \top{SortK{}}()),
            log{}(\dv{SortString{}}("lower-live"))
        ) [label{}("lower-live"), priority{}("50")]
        "#,
    );
    let solver = be08_indeterminate_solver(1, 4);
    let result = execute_observed_with_solver(
        &definition,
        be08_portable_subject(&definition),
        be08_stopped_options(),
        &solver,
        &ObservationOptions::all(),
    );
    let transcript = solver.transcript.borrow().clone();
    assert!(solver.answers.borrow().is_empty());
    assert!(solver.validity.borrow().is_empty());

    assert_eq!(result.leaves.len(), 1, "{result:#?}");
    assert_eq!(result.discarded.len(), 2, "{result:#?}");
    assert_eq!(result.discarded[0].id.rule, "lower-dead");
    assert_eq!(result.discarded[1].id.rule, "trivial");
    assert!(
        result
            .discarded
            .iter()
            .all(|candidate| candidate.reason == UncommittedReason::RolledBack)
    );
    assert_be08_capture(
        "T13 result and solver transcript",
        &(&result, &transcript),
        "47e6c33f4b076f6da8b0c5671f6f4f2bd76e842c5d33a0f594963ced807a41a0",
    );
}

/// T14 / I6. Cursor, transcript, and result captured at 40b5d6d214cdd833e027a814744d9f98c5e7542d.
#[test]
fn ground_io_candidates_are_rejected_without_touching_the_retained_cursor_across_a_cascade() {
    let definition = console_io_definition(
        r#"
        hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
        symbol opaque{}() : SortBool{} [function{}(), total{}(), no-evaluators{}()]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                initial{}(),
                \equals{SortBool{}, SortK{}}(
                    opaque{}(),
                    \dv{SortBool{}}("true")
                )
            ),
            dotk{}()
        ) [label{}("first"), priority{}("10")]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortK{}, R}(
                deadInt{}(X:SortIOInt{}),
                \and{SortK{}}(dotk{}(), \bottom{SortK{}}())
            )
        ) [label{}("dead-int"), simplification{}()]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(initial{}(), \top{SortK{}}()),
            deadInt{}(getc{}(\dv{SortInt{}}("0")))
        ) [label{}("lower-dead"), priority{}("50")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(initial{}(), \top{SortK{}}()),
            keepInt{}(getc{}(\dv{SortInt{}}("0")))
        ) [label{}("lower-live"), priority{}("50")]
        "#,
    );
    let solver = be08_indeterminate_solver(1, 1);
    let (result, _) = execute_disjunction_with_solver_and_io_state_and_observer_with_initial_status(
        &definition,
        vec![console_pattern(&definition, "initial{}()")],
        be08_stopped_options(),
        &solver,
        ExecutionIoState::new(Vec::from(&b"Z"[..])),
        |_| {},
    );
    let transcript = solver.transcript.borrow().clone();

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one lower-group IO error leaf: {result:#?}");
    };
    assert_eq!(leaf.io.cursor(), 0);
    assert!(leaf.io.transcript().is_empty());
    assert!(matches!(
        leaf.halt_reason,
        HaltReason::Simplification(SimplificationError::UnsupportedHook { ref hook, .. })
            if hook == "IO.getc"
    ));
    assert_be08_capture(
        "T14 result and solver transcript",
        &(&result, &transcript),
        "ae953dc614268d551d5967bb08e4c144860c381ca0b5d9a07876d5f6be954be7",
    );
}

/// T16 / cut_terminal. Both complete results captured at 40b5d6d214cdd833e027a814744d9f98c5e7542d;
/// re-pinned after the branch-stop fix, where the sole surviving candidate honours the stop rules,
/// and again when a candidate whose successor normalizes to `\bottom` became the undefined step of
/// its instances rather than a dropped candidate: `first-dead`'s result `dead(tag(10))` is
/// `\bottom` through `dead`'s equation, so the instances `X <Int 0`, where it applies and blocks
/// `stop`, are its `Trivial` leaf at depth 0 (one more satisfiability query, the leaf's), before
/// the stop rule's leaf; and again when the stop rule's leaf came to stand only for `stop`'s own
/// instances, `not (X <Int 0)`: the cut-point leaf's state is restricted to them. Re-taken when
/// `HaltReason::CutPointRule` gained `open` (ruling a8, 2026-12-02: a cut-point leaf is an end):
/// its rendering adds `open: None`, nothing being owed (no reading is recorded anywhere in the
/// result), and nothing else moved; that line is now left out of every capture
/// ([`assert_be08_capture`]), which gives back the digest taken before the field.
#[test]
fn cut_point_and_terminal_rules_after_a_cascade_that_leaves_one_survivor() {
    let definition = be08_portable_definition(
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            dead{}(tag{}(\dv{SortInt{}}("10")))
        ) [label{}("first-dead"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(state{}(X:SortInt{}), \top{SortK{}}()),
            tag{}(\dv{SortInt{}}("50"))
        ) [label{}("stop"), priority{}("50")]
        "#,
    );
    // The step after the survivor is no longer taken, so its validity query is not asked.
    let cut_solver = be08_indeterminate_solver(2, 2);
    let cut = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            cut_point_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
        &cut_solver,
    );
    let terminal_solver = be08_indeterminate_solver(2, 2);
    let terminal = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            terminal_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
        &terminal_solver,
    );
    assert_be08_capture(
        "T16 cut-point and terminal results",
        &(
            &cut,
            &*cut_solver.transcript.borrow(),
            &terminal,
            &*terminal_solver.transcript.borrow(),
        ),
        "5392218d25dc07a936cbdb31fe6dc6f137fe7dded9327c098520520d7aea6412",
    );
    assert!(cut_solver.answers.borrow().is_empty());
    assert!(cut_solver.validity.borrow().is_empty());
    assert!(terminal_solver.answers.borrow().is_empty());
    assert!(terminal_solver.validity.borrow().is_empty());

    // The cascade leaves `stop` as the only candidate, the unique successor of the state: the
    // cut point stops before it and the terminal rule stops after it. `first-dead`'s instances
    // are its undefined step, at depth 0, first.
    let undefined_step = |leaf: &ExecutionLeaf| {
        leaf.depth == 0
            && matches!(&leaf.halt_reason, HaltReason::Trivial { label, .. }
                if label.as_deref() == Some("first-dead"))
    };
    let [trivial, cut_leaf] = cut.leaves.as_slice() else {
        panic!("expected a trivial and a cut-point leaf: {cut:#?}");
    };
    assert!(undefined_step(trivial), "{cut:#?}");
    assert_eq!(cut_leaf.depth, 0);
    let HaltReason::CutPointRule {
        rule, next_states, ..
    } = &cut_leaf.halt_reason
    else {
        panic!("expected a cut-point halt: {:?}", cut_leaf.halt_reason);
    };
    assert_eq!(rule, "stop");
    let [proposed] = next_states.as_slice() else {
        panic!("expected one proposed successor: {next_states:?}");
    };
    assert_eq!(proposed.unique_id, "stop");
    let [trivial, terminal_leaf] = terminal.leaves.as_slice() else {
        panic!("expected a trivial and a terminal leaf: {terminal:#?}");
    };
    assert!(undefined_step(trivial), "{terminal:#?}");
    assert_eq!(terminal_leaf.depth, 1);
    assert_eq!(
        terminal_leaf.halt_reason,
        HaltReason::TerminalRule {
            rule: "stop".into(),
            open: None
        }
    );
    assert_eq!(terminal_leaf.pattern, proposed.pattern);
}

#[cfg(feature = "z3")]
#[test]
fn carries_a_symbolic_remainder_to_lower_priority_rules() {
    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("-1"))
            ) [label{}("negative"), priority{}("10")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
                done{}(\dv{SortInt{}}("20"))
            ) [label{}("fallback"), priority{}("50")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();

    let result = execute_with_solver(
        &definition,
        symbolic_subject(&definition),
        ExecutionOptions {
            max_depth: 1,
            ..ExecutionOptions::default()
        },
        &solver,
    );

    let mut values = result
        .leaves
        .iter()
        .map(|leaf| {
            let Some(value) = written_value(&leaf.pattern.term) else {
                panic!(
                    "expected rewritten domain value, found {:?}",
                    leaf.pattern.term
                );
            };
            value.to_owned()
        })
        .collect::<Vec<_>>();
    values.sort();
    assert_eq!(values, ["-1", "20"]);
    assert!(result.leaves.iter().all(|leaf| {
        leaf.trace
            .iter()
            .all(|entry| entry.kind != TraceKind::Remainder)
    }));
}

#[cfg(feature = "z3")]
#[test]
fn narrows_a_ground_rule_fragment_over_a_symbolic_configuration() {
    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(\dv{SortInt{}}("0")),
                    \top{SortC{}}()
                ),
                done{}(\dv{SortInt{}}("0"))
            ) [label{}("zero")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let subject = symbolic_subject(&definition);
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("ground narrowing should produce an applied and a remaining branch");
    };

    assert_eq!(branches.len(), 1);
    assert!(matches!(
        branches[0].pattern.constraints.as_slice(),
        [Predicate::Equals(left, right)]
            if matches!(left.kind(), TermKind::Variable(_))
                && matches!(right.kind(), TermKind::DomainValue { value, .. } if value == "0")
    ));
    assert!(matches!(
        remainder.pattern.constraints.as_slice(),
        [Predicate::Not(inner)]
            if matches!(inner.as_ref(), Predicate::Equals(_, _))
    ));
}

#[cfg(feature = "z3")]
#[test]
fn narrows_a_constructor_pattern_with_fresh_rule_variables() {
    let definition = symbolic_remainder_definition(
        r#"
            sort SortNarrow{} []
            symbol narrowZero{}() : SortNarrow{} [constructor{}()]
            symbol narrowPair{}(SortNarrow{}, SortNarrow{}) : SortNarrow{} [constructor{}()]
            symbol narrowWrap{}(SortNarrow{}) : SortNarrow{} [constructor{}()]
            axiom{} \rewrites{SortNarrow{}}(
                \and{SortNarrow{}}(
                    narrowWrap{}(
                        narrowPair{}(
                            X:SortNarrow{},
                            narrowZero{}()
                        )
                    ),
                    \top{SortNarrow{}}()
                ),
                X:SortNarrow{}
            ) [label{}("destructure")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let subject = Pattern {
        term: internal_term(&definition, "narrowWrap{}(X:SortNarrow{})"),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("constructor narrowing should produce applied and complementary branches");
    };

    let [branch] = branches.as_slice() else {
        panic!("expected one applied branch, found {branches:?}");
    };
    let TermKind::Variable(result_variable) = branch.pattern.term.kind() else {
        panic!(
            "expected the fresh component variable, found {:?}",
            branch.pattern.term
        );
    };
    let [Predicate::Equals(configuration, constructor)] = branch.pattern.constraints.as_slice()
    else {
        panic!(
            "expected one narrowing equality, found {:?}",
            branch.pattern.constraints
        );
    };
    assert!(
        matches!(configuration.kind(), TermKind::Variable(variable) if variable.name.as_ref() == "X")
    );
    let TermKind::Application {
        symbol, arguments, ..
    } = constructor.kind()
    else {
        panic!("expected constructor pattern, found {constructor:?}");
    };
    assert_eq!(symbol.name.as_ref(), "narrowPair");
    assert!(
        matches!(arguments[0].kind(), TermKind::Variable(variable) if variable == result_variable)
    );
    assert!(
        matches!(arguments[1].kind(), TermKind::Application { symbol, .. }
                if symbol.name.as_ref() == "narrowZero")
    );
    assert_ne!(result_variable.name.as_ref(), "Rule#X");
    let first_name = result_variable.name.clone();
    assert_eq!(fresh.next_index(), 1);
    let [Predicate::Not(remainder_condition)] = remainder.pattern.constraints.as_slice() else {
        panic!(
            "expected a negated remainder, found {:?}",
            remainder.pattern.constraints
        );
    };
    let Predicate::Exists(remainder_variable, remainder_condition) = remainder_condition.as_ref()
    else {
        panic!("fresh narrowing variables must be existential in the remainder");
    };
    assert_eq!(remainder_variable, result_variable);
    assert_eq!(
        remainder_condition.as_ref(),
        &Predicate::Equals(configuration.clone(), constructor.clone())
    );

    let RewriteResult::Branch {
        branches: second, ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("repeated constructor narrowing should still apply");
    };
    assert!(matches!(
        second[0].pattern.term.kind(),
        TermKind::Variable(variable) if variable.name != first_name
    ));
    assert_eq!(fresh.next_index(), 2);
}

#[cfg(feature = "z3")]
#[test]
fn narrows_a_function_pattern_with_a_definedness_condition() {
    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(partial{}(X:SortInt{})),
                    \top{SortC{}}()
                ),
                done{}(X:SortInt{})
            ) [label{}("partial-destructure")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let subject = symbolic_subject(&definition);
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("functional narrowing should produce applied and complementary branches");
    };

    let [branch] = branches.as_slice() else {
        panic!("expected one applied branch, found {branches:?}");
    };
    let TermKind::Application {
        symbol, arguments, ..
    } = branch.pattern.term.kind()
    else {
        panic!("expected done(..), found {:?}", branch.pattern.term);
    };
    assert_eq!(symbol.name.as_ref(), "done");
    let TermKind::Variable(result_variable) = arguments[0].kind() else {
        panic!(
            "expected a fresh function argument, found {:?}",
            branch.pattern.term
        );
    };
    assert!(result_variable.name.starts_with("Ex#"));
    let [
        Predicate::Equals(configuration, function),
        Predicate::Ceil(defined),
    ] = branch.pattern.constraints.as_slice()
    else {
        panic!(
            "expected equality and definedness, found {:?}",
            branch.pattern.constraints
        );
    };
    assert_eq!(function, defined);
    assert!(
        matches!(configuration.kind(), TermKind::Variable(variable) if variable.name.as_ref() == "X")
    );
    assert!(matches!(
        function.kind(),
        TermKind::Application { symbol, arguments, .. }
            if symbol.name.as_ref() == "partial"
                && matches!(arguments[0].kind(), TermKind::Variable(variable) if variable == result_variable)
    ));

    let [Predicate::Not(remainder_condition)] = remainder.pattern.constraints.as_slice() else {
        panic!("expected a negated complementary condition");
    };
    assert!(matches!(
        remainder_condition.as_ref(),
        Predicate::Exists(variable, body)
            if variable == result_variable
                && matches!(body.as_ref(), Predicate::And(predicates) if **predicates == *branch.pattern.constraints.as_slice())
    ));
}

#[cfg(feature = "z3")]
#[test]
fn branches_only_after_complementary_rules_make_the_remainder_unsatisfiable() {
    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("-1"))
            ) [label{}("negative")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("false")
                    )
                ),
                done{}(\dv{SortInt{}}("1"))
            ) [label{}("nonnegative")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch { branches, .. } = rewrite_step_with_solver(
        &definition,
        &symbolic_subject(&definition),
        &mut fresh,
        &solver,
    ) else {
        panic!("complementary rules should form a complete branch");
    };
    assert_eq!(
        branches
            .iter()
            .map(|branch| branch.label.as_deref().unwrap())
            .collect::<Vec<_>>(),
        ["negative", "nonnegative"]
    );
    assert!(
        branches
            .iter()
            .all(|branch| branch.pattern.constraints.len() == 1)
    );
}

#[test]
fn branches_when_multiple_rules_in_one_priority_apply() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("left"))
            ) [label{}("left")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("right"))
            ) [label{}("right")]
            "#,
    );
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch { branches, .. } =
        rewrite_step(&definition, &subject(&definition, "value"), &mut fresh)
    else {
        panic!("both rules should branch");
    };
    assert_eq!(
        branches
            .iter()
            .map(|branch| branch.label.as_deref().unwrap())
            .collect::<Vec<_>>(),
        vec!["left", "right"]
    );
}

#[test]
fn any_mode_uses_declaration_order_within_a_priority() {
    let heat = r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(injectiveFunction{}(X:SortS{})),
                    \top{SortC{}}()
                ),
                done{}(\dv{SortS{}}("heat"))
            ) [label{}("heat")]
        "#;
    let lookup = r#"
             axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(\dv{SortS{}}("value")),
                    \top{SortC{}}()
                ),
                done{}(\dv{SortS{}}("lookup"))
            ) [label{}("lookup")]
        "#;

    // Equal priority: rules are tried in declaration order. Declared first, lookup consumes
    // the whole subject and heat is never tried; declared second, it is never reached,
    // because heat is tried first and its application is indeterminate.
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };

    let lookup_first = definition(&format!("{lookup}{heat}"));
    let mut fresh = FreshCounter::default();
    let result = rewrite_step_sequential_with_solver(
        &lookup_first,
        &subject(&lookup_first, "value"),
        &mut fresh,
        &solver,
    );
    let RewriteResult::Finished(application) = result else {
        panic!("lookup should consume the whole subject before heat: {result:?}");
    };
    assert_eq!(application.label.as_deref(), Some("lookup"));
    assert!(application.pattern.constraints.is_empty());
    assert_eq!(
        application.pattern.term,
        internal_term(&lookup_first, r#"done{}(\dv{SortS{}}("lookup"))"#)
    );

    let heat_first = definition(&format!("{heat}{lookup}"));
    let mut fresh = FreshCounter::default();
    let result = rewrite_step_sequential_with_solver(
        &heat_first,
        &subject(&heat_first, "value"),
        &mut fresh,
        &solver,
    );
    // t493 unique-output: a declared function's injective licenses no decomposition. Matching
    // `injectiveFunction(X)` against `"value"` therefore binds no `X`, so heat, tried first, is
    // an undecided match leaving `X` unbound and the step is indeterminate before lookup is
    // reached.
    let RewriteResult::Indeterminate { reason, .. } = &result else {
        panic!("heat is tried first and leaves its X unbound: {result:?}");
    };
    let unbound = unbound_by_undecided_match(reason, "heat")
        .unwrap_or_else(|| panic!("heat's match is undecided: {result:?}"));
    assert_eq!(
        unbound
            .iter()
            .map(|variable| variable.name.as_ref())
            .collect::<Vec<_>>(),
        ["Rule#X"]
    );
}

#[test]
fn explicit_rewrite_order_precedes_a_trivial_fallback() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortValue{} []
                sort SortState{} []
                symbol target{}() : SortValue{} [constructor{}()]
                symbol state{}(SortValue{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]

                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        state{}(X:SortValue{}),
                        \top{SortState{}}()
                    ),
                    \bottom{SortState{}}()
                ) [label{}("late-generic"), UNIQUE'Unds'ID{}("late-generic")]

                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        state{}(target{}()),
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("early-specific"), UNIQUE'Unds'ID{}("early-specific")]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition = BackendDefinition::internalize_for_source_execution(
        &syntax,
        "MAIN",
        &["early-specific", "late-generic"],
    )
    .expect("definition should internalize");
    let initial = Pattern {
        term: internal_term(&definition, "state{}(target{}())"),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let result = rewrite_step_sequential_with_solver(&definition, &initial, &mut fresh, &NoSolver);

    let RewriteResult::Finished(applied) = result else {
        panic!("the explicit earlier rewrite must precede the trivial fallback: {result:?}");
    };
    assert_eq!(applied.unique_id, "early-specific");
    assert_eq!(applied.label.as_deref(), Some("early-specific"));
    assert_eq!(applied.pattern.term, internal_term(&definition, "done{}()"));
}

/// A right-hand-side existential is a new variable at each application: its name is minted
/// from the request's counter, so it is never reused along a path, even after the variable it
/// named left the state, and it keeps its `Ex#` marker.
#[test]
fn no_name_is_reused_on_a_path() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                \exists{SortC{}}(Y:SortS{}, wrap{}(Y:SortS{}))
            ) [label{}("fresh")]
            "#,
    );
    let pattern = subject(&definition, "value");
    let mut fresh = FreshCounter::for_request(&[&pattern]);
    let only_variable = |result: RewriteResult| match result {
        RewriteResult::Finished(applied) => {
            let variables = &applied.pattern.term.attributes().variables;
            assert_eq!(variables.len(), 1);
            (
                variables.iter().next().unwrap().name.clone(),
                applied.pattern,
            )
        }
        other => panic!("rule should apply: {other:?}"),
    };
    let (first_name, first) = only_variable(rewrite_step(&definition, &pattern, &mut fresh));
    assert_eq!(first_name.as_ref(), "Ex#Y!0");
    // `Ex#Y!0` leaves the state here: the next existential still gets a new name.
    let (second_name, _) = only_variable(rewrite_step(&definition, &first, &mut fresh));
    assert_eq!(second_name.as_ref(), "Ex#Y!1");
    let (repeated_name, _) = only_variable(rewrite_step(&definition, &pattern, &mut fresh));
    assert_eq!(repeated_name.as_ref(), "Ex#Y!2");
    // Identical requests mint identical names.
    let (again, _) = only_variable(rewrite_step(
        &definition,
        &pattern,
        &mut FreshCounter::for_request(&[&pattern]),
    ));
    assert_eq!(again, first_name);
}

fn unbound_rule_definition() -> BackendDefinition {
    let source = r#"[]
        module MAIN
            sort SortS{} []
            symbol d{}() : SortS{} [constructor{}(), functional{}()]
            symbol c{}() : SortS{} [constructor{}(), functional{}()]
            symbol state{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
            symbol test{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
            symbol p{}(SortS{}) : SortS{} [function{}(), functional{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(d{}(), \top{SortS{}}()), state{}(X:SortS{})
            ) [label{}("introduce")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(state{}(Y:SortS{}), \top{SortS{}}()), d{}()
            ) [label{}("discard")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(test{}(Z:SortS{}), \top{SortS{}}()),
                \and{SortS{}}(state{}(W:SortS{}),
                    \equals{SortS{}, SortS{}}(p{}(W:SortS{}), Z:SortS{}))
            ) [label{}("choose")]
        endmodule []"#;
    BackendDefinition::internalize(&parse_definition(source).unwrap(), "MAIN").unwrap()
}

fn unbound_step(
    definition: &BackendDefinition,
    pattern: &Pattern,
    counter: &mut FreshCounter,
) -> Pattern {
    let RewriteResult::Finished(applied) = rewrite_step(definition, pattern, counter) else {
        panic!("the unbound-variable rule should rewrite: {pattern:?}");
    };
    applied.pattern
}

fn the_variable(pattern: &Pattern) -> Variable {
    let variables = &pattern.term.attributes().variables;
    assert_eq!(variables.len(), 1, "{pattern:?}");
    variables.iter().next().unwrap().clone()
}

/// A rule variable that the left-hand side does not bind denotes, at each application, a value
/// the rule introduces: it is minted as `Ex#X!N`, a new name on every application, rather than
/// left as the rule's own `Rule#X`, which would identify the values of two applications.
#[test]
fn an_unbound_rule_variable_is_new_on_each_application() {
    let definition = unbound_rule_definition();
    let initial = Pattern {
        term: internal_term(&definition, "d{}()"),
        constraints: Vec::new(),
    };
    let mut counter = FreshCounter::for_request(&[&initial]);
    let first = unbound_step(&definition, &initial, &mut counter);
    let empty = unbound_step(&definition, &first, &mut counter);
    assert!(empty.term.attributes().variables.is_empty());
    let third = unbound_step(&definition, &empty, &mut counter);
    assert_eq!(the_variable(&first).name.as_ref(), "Ex#X!0");
    assert_eq!(the_variable(&third).name.as_ref(), "Ex#X!1");
}

/// A rule variable bound by no part of the match occurs in the ensures and in the successor's
/// term: both name the same mint, so the successor's condition is about its own new variable.
#[test]
fn a_condition_and_the_successor_name_the_same_mint() {
    let definition = unbound_rule_definition();
    let initial = Pattern {
        term: internal_term(&definition, "test{}(Q:SortS{})"),
        constraints: Vec::new(),
    };
    let mut counter = FreshCounter::for_request(&[&initial]);
    let successor = match rewrite_step(&definition, &initial, &mut counter) {
        RewriteResult::Finished(applied) => applied.pattern,
        RewriteResult::Branch { branches, .. } => branches[0].pattern.clone(),
        other => panic!("the rule should apply: {other:#?}"),
    };
    let minted = successor
        .term
        .attributes()
        .variables
        .iter()
        .find(|variable| variable.name.as_ref() != "Q")
        .cloned()
        .expect("the successor carries the introduced variable");
    assert_eq!(minted.name.as_ref(), "Ex#W!0");
    let mut condition_variables = BTreeSet::new();
    for constraint in &successor.constraints {
        condition_variables.extend(constraint.free_variables());
    }
    assert!(
        condition_variables.contains(&minted),
        "the condition names the successor's variable: {successor:?}"
    );
    assert!(
        condition_variables
            .iter()
            .all(|variable| variable.provenance() != Some(VariableProvenance::Rule)),
        "no rule variable escapes: {successor:?}"
    );
}

/// A request variable spelled like a mint (`Ex-hX-b0`, read verbatim) is never minted again:
/// the counter skips every spelling of the request, free or bound.
#[test]
fn a_request_spelled_like_a_mint_is_not_minted() {
    let definition = unbound_rule_definition();
    let sort = Sort::simple("SortS");
    let initial = Pattern {
        term: internal_term(&definition, "d{}()"),
        constraints: vec![
            Predicate::Equals(
                Term::variable(Variable::new("Ex-hX-b0", sort)),
                internal_term(&definition, "c{}()"),
            ),
            Predicate::Exists(Variable::new("Ex-hX-b1", sort), Arc::new(Predicate::True)),
        ],
    };
    let mut counter = FreshCounter::for_request(&[&initial]);
    let successor = unbound_step(&definition, &initial, &mut counter);
    let minted = successor
        .term
        .attributes()
        .variables
        .iter()
        .next()
        .unwrap()
        .clone();
    assert_eq!(minted.name.as_ref(), "Ex#X!2");
    assert_eq!(encode_variable_name(&minted.name), "Ex-hX-b2");
}

/// `SortElement` carries a hook the backend does not know: its literals are distinct values.
fn set_selection_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortElement{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
                sort SortState{} []
                hooked-symbol setUnit{}() : SortSet{}
                    [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortElement{}) : SortSet{}
                    [function{}(), total{}(), hook{}("SET.element")]
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
                symbol state{}(SortSet{}) : SortState{} [constructor{}()]
                symbol picked{}(SortElement{}, SortSet{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        state{}(setConcat{}(setItem{}(ELEMENT:SortElement{}), REST:SortSet{})),
                        \top{SortState{}}()
                    ),
                    picked{}(ELEMENT:SortElement{}, REST:SortSet{})
                ) [label{}("select")]
            endmodule []"#,
        )
        .expect("set definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("set definition should internalize")
}

#[cfg(feature = "z3")]
fn closed_collection_frame_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortElement{} [hasDomainValues{}()]
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
                sort SortListState{} []
                sort SortSetState{} []
                hooked-symbol listUnit{}() : SortList{}
                    [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol listItem{}(SortElement{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), hook{}("LIST.concat"), assoc{}()]
                hooked-symbol setUnit{}() : SortSet{}
                    [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortElement{}) : SortSet{}
                    [function{}(), total{}(), hook{}("SET.element")]
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
                symbol listState{}(SortList{}) : SortListState{} [constructor{}()]
                symbol listDone{}() : SortListState{} [constructor{}()]
                symbol setState{}(SortSet{}) : SortSetState{} [constructor{}()]
                symbol setDone{}() : SortSetState{} [constructor{}()]
                axiom{} \rewrites{SortListState{}}(
                    \and{SortListState{}}(
                        listState{}(
                            listItem{}(\dv{SortElement{}}("first"))
                        ),
                        \top{SortListState{}}()
                    ),
                    listDone{}()
                ) [label{}("closed-list")]
                axiom{} \rewrites{SortSetState{}}(
                    \and{SortSetState{}}(
                        setState{}(
                            setItem{}(\dv{SortElement{}}("first"))
                        ),
                        \top{SortSetState{}}()
                    ),
                    setDone{}()
                ) [label{}("closed-set")]
            endmodule []"#,
        )
        .expect("closed collection definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("closed collection definition should internalize")
}

#[cfg(feature = "z3")]
fn opaque_set_narrowing_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortElement{} [hasDomainValues{}()]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
                sort SortState{} []
                hooked-symbol setUnit{}() : SortSet{}
                    [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortElement{}) : SortSet{}
                    [function{}(), total{}(), hook{}("SET.element")]
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
                symbol opaqueA{}() : SortSet{} [function{}(), total{}()]
                symbol opaqueB{}() : SortSet{} [function{}(), total{}()]
                symbol state{}(SortSet{}) : SortState{} [constructor{}()]
                symbol selected{}(SortElement{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        state{}(
                            setConcat{}(
                                setItem{}(RULE:SortElement{}),
                                setConcat{}(
                                    opaqueA{}(),
                                    setConcat{}(opaqueB{}(), opaqueB{}())
                                )
                            )
                        ),
                        \top{SortState{}}()
                    ),
                    selected{}(RULE:SortElement{})
                ) [label{}("opaque-set")]
            endmodule []"#,
        )
        .expect("opaque Set definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("opaque Set definition should internalize")
}

/// The key and value sorts carry a hook the backend does not know: their literals are distinct
/// values.
/// The library Map (key and value declared at `KItem`, kk:t405-hook-attribute [ruling.kore]
/// (2)), its keys and values injected: at a Map sort of the text's own the value of an item and
/// of a concatenation would rest on the reading `hook-carries` of hook-at-declared-sort
/// (kk:t207-hook-result-sort (6), (7)), which the selection tests over it are not about.
fn map_selection_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortKey{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortValue{} [hook{}("BOX.Box"), hasDomainValues{}()]
                sort SortKItem{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortKey{}, SortKItem{}}(V:SortKey{})
                )) [subsort{SortKey{}, SortKItem{}}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortValue{}, SortKItem{}}(V:SortValue{})
                )) [subsort{SortValue{}, SortKItem{}}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol mapState{}(SortMap{}) : SortState{} [constructor{}()]
                symbol mapPicked{}(SortKItem{}, SortKItem{}, SortMap{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        mapState{}(
                            mapConcat{}(
                                mapItem{}(KEY:SortKItem{}, VALUE:SortKItem{}),
                                REST:SortMap{}
                            )
                        ),
                        \top{SortState{}}()
                    ),
                    mapPicked{}(KEY:SortKItem{}, VALUE:SortKItem{}, REST:SortMap{})
                ) [label{}("map-select")]
            endmodule []"#,
        )
        .expect("map definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("map definition should internalize")
}

#[cfg(feature = "z3")]
/// The key and value sorts carry a hook the backend does not know: their literals are distinct
/// values.
fn closed_map_narrowing_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortKey{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortValue{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol mapState{}(SortMap{}) : SortState{} [constructor{}()]
                symbol mixedState{}(SortValue{}, SortMap{}) : SortState{} [constructor{}()]
                symbol select{}(SortValue{}) : SortValue{} [function{}(), total{}()]
                symbol done{}() : SortState{} [constructor{}()]
                symbol selected{}(SortValue{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        mapState{}(
                            mapConcat{}(
                                mapItem{}(
                                    \dv{SortKey{}}("first"),
                                    \dv{SortValue{}}("first-value")
                                ),
                                mapItem{}(
                                    \dv{SortKey{}}("second"),
                                    \dv{SortValue{}}("second-value")
                                )
                            )
                        ),
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("closed-map")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        mixedState{}(
                            select{}(RULE:SortValue{}),
                            mapConcat{}(
                                mapItem{}(
                                    \dv{SortKey{}}("first"),
                                    \dv{SortValue{}}("first-value")
                                ),
                                mapItem{}(
                                    \dv{SortKey{}}("second"),
                                    \dv{SortValue{}}("second-value")
                                )
                            )
                        ),
                        \top{SortState{}}()
                    ),
                    selected{}(RULE:SortValue{})
                ) [label{}("mixed-unification")]
            endmodule []"#,
        )
        .expect("closed map definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("closed map definition should internalize")
}

#[cfg(feature = "z3")]
/// The key and value sorts carry a hook the backend does not know: their literals are distinct
/// values. The map is the library Map, as in [`map_selection_definition`].
fn symbolic_map_key_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortKey{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortValue{} [hook{}("BOX.Box"), hasDomainValues{}()]
                sort SortKItem{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortKey{}, SortKItem{}}(V:SortKey{})
                )) [subsort{SortKey{}, SortKItem{}}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortValue{}, SortKItem{}}(V:SortValue{})
                )) [subsort{SortValue{}, SortKItem{}}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol mapState{}(SortMap{}) : SortState{} [constructor{}()]
                symbol mapPicked{}(SortKItem{}, SortMap{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        mapState{}(
                            mapConcat{}(
                                mapItem{}(inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("wanted")), VALUE:SortKItem{}),
                                REST:SortMap{}
                            )
                        ),
                        \top{SortState{}}()
                    ),
                    mapPicked{}(VALUE:SortKItem{}, REST:SortMap{})
                ) [label{}("select-wanted")]
            endmodule []"#,
        )
        .expect("symbolic map-key definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("symbolic map-key definition should internalize")
}

#[cfg(feature = "z3")]
fn shared_symbolic_map_key_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortKey{} []
                sort SortValue{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol request{}(SortMap{}, SortKey{}) : SortState{} [constructor{}()]
                symbol exact{}() : SortState{} [constructor{}()]
                symbol different{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        request{}(
                            mapConcat{}(
                                mapItem{}(KEY:SortKey{}, VALUE:SortValue{}),
                                REST:SortMap{}
                            ),
                            KEY:SortKey{}
                        ),
                        \top{SortState{}}()
                    ),
                    exact{}()
                ) [label{}("exact")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        request{}(
                            mapConcat{}(
                                mapItem{}(ENTRY:SortKey{}, VALUE:SortValue{}),
                                REST:SortMap{}
                            ),
                            REQUESTED:SortKey{}
                        ),
                        \not{SortState{}}(
                            \equals{SortKey{}, SortState{}}(
                                ENTRY:SortKey{},
                                REQUESTED:SortKey{}
                            )
                        )
                    ),
                    different{}()
                ) [label{}("different")]
            endmodule []"#,
        )
        .expect("shared symbolic map-key definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("shared symbolic map-key definition should internalize")
}

/// The library Map, its keys and values injected, as in [`map_selection_definition`].
#[cfg(feature = "z3")]
fn map_not_in_keys_rewrite_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortKey{} []
                sort SortValue{} []
                sort SortKItem{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortKey{}, SortKItem{}}(V:SortKey{})
                )) [subsort{SortKey{}, SortKItem{}}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortValue{}, SortKItem{}}(V:SortValue{})
                )) [subsort{SortValue{}, SortKItem{}}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-symbol inKeys{}(SortKItem{}, SortMap{}) : SortBool{}
                    [function{}(), total{}(), hook{}("MAP.in_keys")]
                symbol state{}(SortBool{}, SortKey{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        state{}(
                            inKeys{}(
                                inj{SortKey{}, SortKItem{}}(KEY:SortKey{}),
                                mapConcat{}(
                                    mapItem{}(
                                        inj{SortKey{}, SortKItem{}}(ENTRY:SortKey{}),
                                        inj{SortValue{}, SortKItem{}}(VALUE:SortValue{})
                                    ),
                                    REST:SortMap{}
                                )
                            ),
                            CONTEXT:SortKey{}
                        ),
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("not-in-keys")]
            endmodule []"#,
        )
        .expect("map not-in-keys definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("map not-in-keys definition should internalize")
}

/// The overload-greater `upper` as kompile writes it: no constructor, but `anywhere{}(),
/// functional{}(), injective{}()`, its overload axiom one of its equations.
const KOMPILED_UPPER: &str = "anywhere{}(), functional{}(), injective{}()";
/// `upper` declared a constructor. It heads its overload axiom, so it is equated (a8's left-side
/// test counts overload axioms) and no free constructor (rel53's `constructors-unless-equated`).
const CONSTRUCTOR_UPPER: &str = "constructor{}()";

/// The rule `overloadState(upper(X)) => overloadResult(X)` over the overload of `upper` over the
/// constructor `lower`, `upper` declared `upper`.
fn overload_rewrite_definition(upper: &str) -> BackendDefinition {
    let source = [
        r#"[]
            module MAIN
                sort SortToken{} [hasDomainValues{}()]
                sort SortSub{} []
                sort SortTop{} []
                sort SortState{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                symbol token{}(SortToken{}) : SortSub{} [constructor{}()]
                symbol lower{}(SortSub{}) : SortSub{} [constructor{}()]
                symbol upper{}(SortTop{}) : SortTop{} ["#,
        upper,
        r#"]
                symbol overloadState{}(SortTop{}) : SortState{} [constructor{}()]
                symbol overloadResult{}(SortTop{}) : SortState{} [constructor{}()]
                axiom{R} \exists{R}(Val:SortTop{},
                    \equals{SortTop{}, R}(Val:SortTop{},
                        inj{SortSub{}, SortTop{}}(From:SortSub{})))
                    [subsort{SortSub{}, SortTop{}}()]
                axiom{R} \equals{SortTop{}, R}(
                    upper{}(inj{SortSub{}, SortTop{}}(Y:SortSub{})),
                    inj{SortSub{}, SortTop{}}(lower{}(Y:SortSub{}))
                ) [symbol-overload{}(upper{}(), lower{}())]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        overloadState{}(upper{}(X:SortTop{})),
                        \top{SortState{}}()
                    ),
                    overloadResult{}(X:SortTop{})
                ) [label{}("overload-match")]
            endmodule []"#,
    ]
    .concat();
    let syntax = parse_definition(&source).expect("overload rewrite definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("overload rewrite definition should internalize")
}

#[cfg(feature = "z3")]
fn ite_rewrite_definition(lhs: &str) -> BackendDefinition {
    let source = r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortValue{} []
                sort SortState{} []
                hooked-symbol ite{}(SortBool{}, SortValue{}, SortValue{}) : SortValue{}
                    [function{}(), total{}(), hook{}("KEQUAL.ite")]
                symbol chosen{}() : SortValue{} [constructor{}()]
                symbol rejected{}() : SortValue{} [constructor{}()]
                symbol state{}(SortValue{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        $LHS,
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("choose")]
            endmodule []"#
        .replace("$LHS", lhs);
    // Kompile's constructor sentences (`support::with_constructor_axioms`): `chosen` and
    // `rejected` are apart, and `state` decomposes, by written sentences, so each branch's match
    // rests on the `ite` split alone, not on kk:t396-ctor-attribute-alone.
    let syntax =
        with_constructor_axioms(parse_definition(&source).expect("ITE definition should parse"));
    BackendDefinition::internalize(&syntax, "MAIN").expect("ITE definition should internalize")
}

fn scalar_equality_rewrite_definition(
    equality_hook: &str,
    operand_sort: &str,
    sort_hook: &str,
) -> BackendDefinition {
    let source = r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort $SORT{} [hook{}("$SORT_HOOK"), hasDomainValues{}()]
                sort SortState{} []
                hooked-symbol equal{}($SORT{}, $SORT{}) : SortBool{}
                    [function{}(), total{}(), hook{}("$EQUALITY_HOOK")]
                symbol value{}() : $SORT{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                symbol state{}(SortBool{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        state{}(equal{}(VALUE:$SORT{}, value{}())),
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("scalar-equality")]
            endmodule []"#
        .replace("$EQUALITY_HOOK", equality_hook)
        .replace("$SORT_HOOK", sort_hook)
        .replace("$SORT", operand_sort);
    let syntax = parse_definition(&source).expect("scalar equality definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("scalar equality definition should internalize")
}

fn boolean_rewrite_definition(lhs: &str) -> BackendDefinition {
    let source = r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortState{} []
                hooked-symbol and{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.and")]
                hooked-symbol or{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.or")]
                hooked-symbol not{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not")]
                symbol state{}(SortBool{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        $LHS,
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("boolean")]
            endmodule []"#
        .replace("$LHS", lhs);
    let syntax = parse_definition(&source).expect("Boolean definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("Boolean definition should internalize")
}

#[test]
fn executes_to_a_stuck_normal_form_and_records_the_trace() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("zero")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("one"))
            ) [label{}("first")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("one")), \top{SortC{}}()),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("second")]
            "#,
    );

    let result = execute(
        &definition,
        subject(&definition, "zero"),
        ExecutionOptions::default(),
    );
    assert_eq!(result.leaves.len(), 1);
    let leaf = &result.leaves[0];
    assert_eq!(leaf.depth, 2);
    assert_eq!(leaf.halt_reason, HaltReason::Stuck);
    assert_eq!(
        leaf.trace
            .iter()
            .map(|entry| (entry.depth, entry.label.as_deref().unwrap()))
            .collect::<Vec<_>>(),
        vec![(1, "first"), (2, "second")]
    );
    assert_eq!(written_value(&leaf.pattern.term), Some("done"));

    let compact = execute(
        &definition,
        subject(&definition, "zero"),
        ExecutionOptions {
            retain_trace: false,
            ..ExecutionOptions::default()
        },
    );
    let [compact_leaf] = compact.leaves.as_slice() else {
        panic!("expected one compact leaf");
    };
    assert_eq!(compact_leaf.depth, leaf.depth);
    assert_eq!(compact_leaf.pattern, leaf.pattern);
    assert_eq!(compact_leaf.halt_reason, leaf.halt_reason);
    assert!(compact_leaf.trace.is_empty());
}

fn assert_not_iteration_limit(reason: &HaltReason) {
    assert!(!matches!(
        reason,
        HaltReason::Simplification(
            SimplificationError::IterationLimit { .. }
                | SimplificationError::PredicateIterationLimit { .. }
        )
    ));
}

fn long_requires_chain() -> String {
    let mut theory = String::new();
    for index in 0..=128 {
        theory.push_str(&format!(
            "symbol chain{index}{{}}() : SortS{{}} [function{{}}()]\n"
        ));
    }
    for index in 0..128 {
        let next = index + 1;
        theory.push_str(&format!(
            r#"
                axiom{{R}} \implies{{R}}(
                    \top{{R}}(),
                    \equals{{SortS{{}}, R}}(
                        chain{index}{{}}(),
                        \and{{SortS{{}}}}(chain{next}{{}}(), \top{{SortS{{}}}}())
                    )
                ) [label{{}}("chain-{index}"), simplification{{}}()]
                "#
        ));
    }
    theory.push_str(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    chain128{}(),
                    \and{SortS{}}(\dv{SortS{}}("done"), \top{SortS{}}())
                )
            ) [label{}("chain-done"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \equals{SortS{}, SortC{}}(
                        chain0{}(),
                        \dv{SortS{}}("done")
                    )
                ),
                done{}(\dv{SortS{}}("rewritten"))
            ) [label{}("conditional")]
            "#,
    );
    theory
}

fn deep_concrete_recursion_definition() -> BackendDefinition {
    definition(
        r#"
            sort SortElement{} [hasDomainValues{}()]
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortList{}
                [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
            hooked-symbol listUnit{}() : SortList{}
                [function{}(), total{}(), hook{}("LIST.unit")]
            hooked-symbol listItem{}(SortElement{}) : SortList{}
                [function{}(), total{}(), hook{}("LIST.element")]
            hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
                [function{}(), hook{}("LIST.concat"), assoc{}()]
            hooked-symbol intAdd{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), total{}(), hook{}("INT.add")]
            symbol size{}(SortList{}) : SortInt{} [function{}()]
            symbol stackState{}(SortList{}) : SortC{}
                [constructor{}(), functional{}(), injective{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortInt{}, R}(
                    size{}(listUnit{}()),
                    \and{SortInt{}}(
                        \dv{SortInt{}}("0"),
                        \top{SortInt{}}()
                    )
                )
            ) [label{}("size-unit"), simplification{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortInt{}, R}(
                    size{}(
                        listConcat{}(
                            listItem{}(Head:SortElement{}),
                            Tail:SortList{}
                        )
                    ),
                    \and{SortInt{}}(
                        intAdd{}(
                            \dv{SortInt{}}("1"),
                            size{}(Tail:SortList{})
                        ),
                        \top{SortInt{}}()
                    )
                )
            ) [label{}("size-cons"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    stackState{}(Stack:SortList{}),
                    \equals{SortInt{}, SortC{}}(
                        size{}(Stack:SortList{}),
                        \dv{SortInt{}}("1024")
                    )
                ),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("conditional")]
            "#,
    )
}

fn concrete_chain(definition: &BackendDefinition, depth: usize) -> Term {
    let definition = match internal_term(definition, "listUnit{}()").kind() {
        TermKind::List { definition, .. } => definition.clone(),
        term => panic!("expected native list unit, found {term:?}"),
    };
    Term::list(
        definition,
        (0..depth)
            .map(|index| Term::raw_domain_value(Sort::simple("SortElement"), index.to_string()))
            .collect(),
        None,
    )
}

/// `start => held(g(a))` (and `start => b` when `branching`), with the simplification equation
/// `g(X) = g(g(X))`: simplifying any `g` application exhausts every budget, and nothing else
/// in the definition simplifies.
pub(crate) fn growing_equation_definition(branching: bool) -> BackendDefinition {
    let right_rule = if branching {
        r#"
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(start{}(), \top{SortS{}}()),
                    \and{SortS{}}(b{}(), \top{SortS{}}())
                ) [label{}("to-b")]"#
    } else {
        ""
    };
    let source = format!(
        r#"[]
            module MAIN
                sort SortS{{}} []
                symbol start{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol b{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol held{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol g{{}}(SortS{{}}) : SortS{{}} [function{{}}(), functional{{}}()]
                axiom{{R}} \exists{{R}}(V:SortS{{}}, \equals{{SortS{{}}, R}}(V:SortS{{}}, g{{}}(X:SortS{{}}))) []
                axiom{{R}} \implies{{R}}(
                    \top{{R}}(),
                    \equals{{SortS{{}}, R}}(
                        g{{}}(X:SortS{{}}),
                        \and{{SortS{{}}}}(g{{}}(g{{}}(X:SortS{{}})), \top{{SortS{{}}}}())
                    )
                ) [label{{}}("grow"), simplification{{}}()]
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}(start{{}}(), \top{{SortS{{}}}}()),
                    \and{{SortS{{}}}}(held{{}}(g{{}}(a{{}}())), \top{{SortS{{}}}}())
                ) [label{{}}("to-g")]
                {right_rule}
            endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

fn execute_growing_equation(definition: &BackendDefinition) -> ExecutionResult {
    execute(
        definition,
        Pattern {
            term: internal_term(definition, "start{}()"),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            max_simplification_iterations: 3,
            ..ExecutionOptions::default()
        },
    )
}

fn term_budget_exhausted(limit: usize) -> BackendDiagnostic {
    BackendDiagnostic::SimplificationBudgetExhausted {
        limit,
        subject: BudgetSubject::Term,
    }
}

fn leaf_ending_in<'a>(result: &'a ExecutionResult, head: &str) -> &'a ExecutionLeaf {
    result
        .leaves
        .iter()
        .find(|leaf| {
            matches!(
                leaf.pattern.term.kind(),
                TermKind::Application { symbol, .. } if symbol.name.as_ref() == head
            )
        })
        .unwrap_or_else(|| panic!("no leaf headed by {head}: {:?}", result.leaves))
}

/// The leaf of a path that exhausted the simplification budget carries the diagnostic itself,
/// with no collector around the call; the path met the exhaustion at every simplification of
/// `g(a)` and records it once.
#[test]
fn execution_leaf_carries_the_budget_exhaustion_of_its_path_without_a_collector() {
    let definition = growing_equation_definition(false);

    let result = execute_growing_equation(&definition);

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one execution leaf, found {:?}", result.leaves);
    };
    assert_eq!(leaf.halt_reason, HaltReason::Stuck);
    assert_eq!(leaf.depth, 1);
    assert_eq!(
        leaf.diagnostics,
        [
            term_budget_exhausted(3),
            END_COUNT[0].clone(),
            END_COUNT[1].clone()
        ]
    );
}

/// The readings a stuck leaf of [`growing_equation_definition`] records for the count its path
/// owes (T400-END: a stuck leaf is an end, its state claimed reached). Each rule's right side
/// writes an application of a `functional{}()` constructor (`held(..)`, `b()`), so a default run
/// records the pair, t400's `one-value` and t397's `functional-axiom`, at each leaf's end. They
/// are facts of the leaf's own path, beside the budget's diagnostic, never in its place.
const END_COUNT: [BackendDiagnostic; 2] = [
    BackendDiagnostic::ParameterReading(crate::support::ONE_VALUE),
    BackendDiagnostic::ParameterReading(crate::support::FUNCTIONAL_AXIOM),
];

/// Only the path that reaches the exhausting equation carries its diagnostic: the sibling that
/// rewrote to a constructor shares the parent state, which emitted nothing, and no later state.
/// Each leaf records the count of its own end ([`END_COUNT`]).
#[test]
fn execution_attributes_a_diagnostic_to_the_branch_that_emitted_it_only() {
    let definition = growing_equation_definition(true);

    let result = execute_growing_equation(&definition);

    assert_eq!(result.leaves.len(), 2, "{:?}", result.leaves);
    let exhausted = leaf_ending_in(&result, "held");
    let normal = leaf_ending_in(&result, "b");
    assert_eq!(exhausted.halt_reason, HaltReason::Stuck);
    assert_eq!(
        exhausted.diagnostics,
        [
            term_budget_exhausted(3),
            END_COUNT[0].clone(),
            END_COUNT[1].clone()
        ]
    );
    assert_eq!(normal.halt_reason, HaltReason::Stuck);
    assert_eq!(normal.diagnostics, END_COUNT);
}

/// A caller collecting around the whole execution, as a same-thread adapter does, still receives
/// every diagnostic in emission order under the collection's rules, although the execution now
/// collects per state inside. The expected list is the one this collection returned before
/// execution collected per state (d4a50b3f): one exhaustion for each simplification of a `g`
/// state (the term simplification before the step and the externalisation of the stuck leaf).
#[test]
fn a_collector_around_execution_sees_every_diagnostic_of_every_path() {
    let definition = growing_equation_definition(true);

    let (result, diagnostics) = diagnostic::collect(|| execute_growing_equation(&definition));

    assert_eq!(diagnostics, COLLECTED_AROUND_GROWING_BRANCHES);
    assert_eq!(
        leaf_ending_in(&result, "held").diagnostics,
        [
            term_budget_exhausted(3),
            END_COUNT[0].clone(),
            END_COUNT[1].clone()
        ]
    );
    assert_eq!(leaf_ending_in(&result, "b").diagnostics, END_COUNT);
}

const COLLECTED_AROUND_GROWING_BRANCHES: &[BackendDiagnostic] = &[
    BackendDiagnostic::SimplificationBudgetExhausted {
        limit: 3,
        subject: BudgetSubject::Term,
    },
    BackendDiagnostic::SimplificationBudgetExhausted {
        limit: 3,
        subject: BudgetSubject::Term,
    },
];

/// A higher-priority rule `first` (`X < 0`, to `tag(10)`) and a lower-priority rule applied to
/// its remainder; `grow` is a partial function whose simplification equation never terminates,
/// so constructing the lower candidate's right-hand side exhausts the budget.
const LOWER_GROW_RULES: &str = r#"
    symbol grow{}(SortK{}) : SortK{} [function{}()]
    axiom{R} \implies{R}(
        \top{R}(),
        \equals{SortK{}, R}(
            grow{}(X:SortK{}),
            \and{SortK{}}(grow{}(grow{}(X:SortK{})), \top{SortK{}}())
        )
    ) [label{}("grow"), simplification{}()]
    axiom{} \rewrites{SortK{}}(
        \and{SortK{}}(
            state{}(X:SortInt{}),
            \equals{SortBool{}, SortK{}}(
                lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                \dv{SortBool{}}("true")
            )
        ),
        tag{}(\dv{SortInt{}}("10"))
    ) [label{}("first"), priority{}("10")]
    axiom{} \rewrites{SortK{}}(
        \and{SortK{}}(state{}(X:SortInt{}), \top{SortK{}}()),
        held{}(grow{}(tag{}(\dv{SortInt{}}("50"))))
    ) [label{}("lower-grow"), priority{}("50")]
"#;

/// `first` as above and a lower-priority rule whose condition `kpred(expand(dotk))` exhausts
/// the budget whenever it is simplified: in the lower candidate's own condition and in the
/// remainder the lower group leaves, `X >= 0` and the negated condition.
const LOWER_CONDITION_RULES: &str = r#"
    symbol kpred{}(SortK{}) : SortBool{} [function{}(), total{}(), no-evaluators{}()]
    axiom{} \rewrites{SortK{}}(
        \and{SortK{}}(
            state{}(X:SortInt{}),
            \equals{SortBool{}, SortK{}}(
                lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                \dv{SortBool{}}("true")
            )
        ),
        tag{}(\dv{SortInt{}}("10"))
    ) [label{}("first"), priority{}("10")]
    axiom{} \rewrites{SortK{}}(
        \and{SortK{}}(
            state{}(X:SortInt{}),
            \equals{SortBool{}, SortK{}}(
                kpred{}(expand{}(dotk{}())),
                \dv{SortBool{}}("true")
            )
        ),
        tag{}(\dv{SortInt{}}("50"))
    ) [label{}("lower-condition"), priority{}("50")]
"#;

fn satisfiable_solver() -> FixedSolver {
    FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    }
}

fn budget_one(branch_mode: ExecutionBranchMode, max_breadth: Option<usize>) -> ExecutionOptions {
    ExecutionOptions {
        branch_mode,
        max_breadth,
        max_simplification_iterations: 1,
        ..ExecutionOptions::default()
    }
}

fn predicates_budget_exhausted(limit: usize) -> BackendDiagnostic {
    BackendDiagnostic::SimplificationBudgetExhausted {
        limit,
        subject: BudgetSubject::Predicates,
    }
}

/// What a path through the `lower-grow` candidate's step records: the reading `applied-blocks`
/// its undefined step takes ([`applied_blocks_reading`]), then the work of the candidate's
/// construction ([`lower_grow_work`]).
fn lower_grow_diagnostics(definition: &BackendDefinition) -> Vec<BackendDiagnostic> {
    let mut diagnostics = vec![applied_blocks_reading()];
    diagnostics.extend(lower_grow_work(definition));
    diagnostics
}

/// The reading `applied-blocks` of `rule-blocks-with-undefined-result`
/// (kk:t03-applied-rule-blocks), which a default-mode step takes where an undefined step's
/// right-hand side may have no value: its instances have no successor and are not final under
/// it, while under `undefined-rhs-does-not-block` the larger numbers are tried there or they are
/// final.
fn applied_blocks_reading() -> BackendDiagnostic {
    BackendDiagnostic::ParameterReading(k_rust_backend::open_point::ParameterReading {
        parameter: "rule-blocks-with-undefined-result",
        reading: "applied-blocks",
    })
}

/// What constructing the `lower-grow` candidate emits: the definedness obligation of
/// `grow(tag(50))` exhausts the budget through the `grow` equation's condition, and so does
/// the right-hand side itself.
fn lower_grow_work(definition: &BackendDefinition) -> Vec<BackendDiagnostic> {
    vec![
        predicates_budget_exhausted(1),
        BackendDiagnostic::RuleConditionUnsimplified {
            rule_id: "grow".to_owned(),
            origin: first_origin(definition, "grow"),
            limit: 1,
        },
        term_budget_exhausted(1),
    ]
}

/// The `Trivial` leaf of the undefined step of rule `rule_id`.
fn undefined_step_leaf<'a>(result: &'a ExecutionResult, rule_id: &str) -> &'a ExecutionLeaf {
    result
        .leaves
        .iter()
        .find(|leaf| {
            matches!(&leaf.halt_reason, HaltReason::Trivial { rule_id: Some(rule), .. } if rule == rule_id)
        })
        .unwrap_or_else(|| panic!("no undefined step of {rule_id}: {:#?}", result.leaves))
}

fn leaf_with_term<'a>(
    definition: &BackendDefinition,
    result: &'a ExecutionResult,
    term: &str,
) -> &'a ExecutionLeaf {
    let term = internal_term(definition, term);
    result
        .leaves
        .iter()
        .find(|leaf| leaf.pattern.term == term)
        .unwrap_or_else(|| panic!("no leaf with term {term:?}: {:#?}", result.leaves))
}

/// Diagnostics emitted while the step builds one candidate belong to that candidate's path
/// only, although the parent's expansion emitted them: the sibling `first` path carries none.
#[test]
fn a_step_attributes_a_candidates_own_work_to_that_candidate_only() {
    let definition = be08_portable_definition(LOWER_GROW_RULES);

    let result = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        budget_one(ExecutionBranchMode::ExploreAll, None),
        &satisfiable_solver(),
    );

    // The carried definedness of `grow(tag(50))` leaves its failing instances an undefined
    // step, derived from the same construction.
    assert_eq!(result.leaves.len(), 3, "{:#?}", result.leaves);
    let lower = leaf_ending_in(&result, "held");
    let first = leaf_with_term(&definition, &result, r#"tag{}(\dv{SortInt{}}("10"))"#);
    let undefined = undefined_step_leaf(&result, "lower-grow");
    assert_eq!(lower.halt_reason, HaltReason::Stuck);
    assert_eq!(lower.diagnostics, lower_grow_diagnostics(&definition));
    assert_eq!(first.halt_reason, HaltReason::Stuck);
    // The step's successor set rests on the reading its undefined step took, so the sibling
    // records it too; none of the candidate's work.
    assert_eq!(first.diagnostics, [applied_blocks_reading()]);
    assert_eq!(undefined.diagnostics, lower_grow_diagnostics(&definition));
    // The lower rule was applied to the remainder `not (X < 0)`: the undefined step keeps it,
    // beside the failing obligation.
    assert!(
        matches!(
            undefined.pattern.constraints.as_slice(),
            [Predicate::Not(remainder), Predicate::Not(obligation)]
                if matches!(**remainder, Predicate::Term(_))
                    && matches!(**obligation, Predicate::And(_) | Predicate::Ceil(_))
        ),
        "{undefined:#?}"
    );
}

/// A state cut off by the breadth bound is never expanded; its leaf carries what its path
/// accumulated up to it, including its share of the parent's step.
#[test]
fn a_breadth_bound_frontier_state_carries_the_diagnostics_of_its_derivation() {
    let definition = be08_portable_definition(LOWER_GROW_RULES);

    let result = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        budget_one(ExecutionBranchMode::ExploreAll, Some(1)),
        &satisfiable_solver(),
    );

    // The undefined step is a leaf of the step, not a frontier state.
    assert_eq!(result.leaves.len(), 3, "{:#?}", result.leaves);
    assert_eq!(
        undefined_step_leaf(&result, "lower-grow").diagnostics,
        lower_grow_diagnostics(&definition)
    );
    let lower = leaf_ending_in(&result, "held");
    let first = leaf_with_term(&definition, &result, r#"tag{}(\dv{SortInt{}}("10"))"#);
    assert_eq!(lower.halt_reason, HaltReason::BreadthBound);
    assert_eq!(lower.diagnostics, lower_grow_diagnostics(&definition));
    assert_eq!(first.halt_reason, HaltReason::BreadthBound);
    assert_eq!(first.diagnostics, [applied_blocks_reading()]);
}

/// A branch leaf is the parent state: it carries the parent path's diagnostics, and each
/// candidate it reports carries the diagnostics of its own construction and simplification.
#[test]
fn a_branch_leaf_reports_each_candidates_diagnostics_on_that_candidate() {
    let definition = be08_portable_definition(LOWER_GROW_RULES);

    let result = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        budget_one(ExecutionBranchMode::StopAtBranch, None),
        &satisfiable_solver(),
    );

    // The undefined step precedes the branch leaf.
    let [undefined, leaf] = result.leaves.as_slice() else {
        panic!(
            "expected an undefined step and one branch leaf: {:#?}",
            result.leaves
        );
    };
    assert_eq!(undefined.diagnostics, lower_grow_diagnostics(&definition));
    assert!(
        matches!(&undefined.halt_reason, HaltReason::Trivial { rule_id: Some(rule), .. } if rule == "lower-grow")
    );
    // The branch leaf's step took `applied-blocks` at its undefined step.
    assert_eq!(leaf.diagnostics, [applied_blocks_reading()]);
    let HaltReason::Branch {
        branches,
        remainder: None,
        ..
    } = &leaf.halt_reason
    else {
        panic!("expected a branch without a remainder: {leaf:#?}");
    };
    let candidates = branches
        .iter()
        .map(|branch| (branch.label.as_deref().unwrap(), branch.diagnostics.clone()))
        .collect::<Vec<_>>();
    // Each candidate records, after its own work, the reading its step took at the undefined
    // step (`with_blocking_reading`).
    let mut lower_grow = lower_grow_work(&definition);
    lower_grow.push(applied_blocks_reading());
    assert_eq!(
        candidates,
        [
            ("lower-grow", lower_grow),
            ("first", vec![applied_blocks_reading()])
        ]
    );
}

/// Work on the remainder a lower-priority group leaves (the simplification of its negated
/// condition) belongs to the remainder path, and the lower candidate's condition to that
/// candidate; the higher-priority branch retained before them carries neither.
#[test]
fn remainder_work_is_attributed_to_the_remainder_path() {
    let definition = be08_portable_definition(LOWER_CONDITION_RULES);

    let explored = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        budget_one(ExecutionBranchMode::ExploreAll, None),
        &satisfiable_solver(),
    );

    assert_eq!(explored.leaves.len(), 3, "{:#?}", explored.leaves);
    let lower = leaf_with_term(&definition, &explored, r#"tag{}(\dv{SortInt{}}("50"))"#);
    let first = leaf_with_term(&definition, &explored, r#"tag{}(\dv{SortInt{}}("10"))"#);
    let remainder = leaf_ending_in(&explored, "state");
    assert_eq!(lower.diagnostics, [predicates_budget_exhausted(1)]);
    assert_eq!(first.diagnostics, []);
    assert_eq!(remainder.diagnostics, [predicates_budget_exhausted(1)]);

    // The sequential step feeds `lower-condition` what `first` left and attributes alike.
    let sequential = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        ExecutionOptions {
            mode: ExecutionMode::Any,
            ..budget_one(ExecutionBranchMode::ExploreAll, None)
        },
        &satisfiable_solver(),
    );
    let attributed = |result: &ExecutionResult| {
        [
            r#"tag{}(\dv{SortInt{}}("50"))"#,
            r#"tag{}(\dv{SortInt{}}("10"))"#,
        ]
        .map(|term| {
            leaf_with_term(&definition, result, term)
                .diagnostics
                .clone()
        })
    };
    assert_eq!(attributed(&sequential), attributed(&explored));
    assert_eq!(
        leaf_ending_in(&sequential, "state").diagnostics,
        [predicates_budget_exhausted(1)]
    );

    let stopped = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        budget_one(ExecutionBranchMode::StopAtBranch, None),
        &satisfiable_solver(),
    );
    let [leaf] = stopped.leaves.as_slice() else {
        panic!("expected one branch leaf: {:#?}", stopped.leaves);
    };
    let HaltReason::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = &leaf.halt_reason
    else {
        panic!("expected a branch with a remainder: {leaf:#?}");
    };
    assert_eq!(leaf.diagnostics, []);
    assert_eq!(remainder.diagnostics, [predicates_budget_exhausted(1)]);
    let candidates = branches
        .iter()
        .map(|branch| (branch.label.as_deref().unwrap(), branch.diagnostics.clone()))
        .collect::<Vec<_>>();
    assert_eq!(
        candidates,
        [
            ("lower-condition", vec![predicates_budget_exhausted(1)]),
            ("first", Vec::new())
        ]
    );
}

/// A state whose term exhausts the budget, then is cancelled during its rewrite step after
/// the step's own work emitted a diagnostic: the cancelled leaf carries both, the state's
/// simplification and the step work done on its path before the interruption.
#[test]
fn a_cancelled_expansion_keeps_the_diagnostics_of_the_work_done_before_it() {
    let definition = be08_portable_definition(
        r#"
        symbol hold{}(SortK{}, SortInt{}) : SortK{} [constructor{}(), total{}(), injective{}()]
        symbol kpred{}(SortK{}) : SortBool{} [function{}(), total{}(), no-evaluators{}()]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                hold{}(K:SortK{}, X:SortInt{}),
                \and{SortK{}}(
                    \equals{SortBool{}, SortK{}}(
                        kpred{}(expand{}(dotk{}())),
                        \dv{SortBool{}}("true")
                    ),
                    \equals{SortBool{}, SortK{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                )
            ),
            tag{}(\dv{SortInt{}}("10"))
        ) [label{}("guarded"), priority{}("10")]
        "#,
    );
    let subject = definition
        .admit_unverified(
            &parse_pattern(r#"hold{}(expand{}(dotk{}()), X:SortInt{})"#).unwrap(),
            &[],
        )
        .internalize_pattern()
        .unwrap();
    let token = CancellationToken::new();
    let solver = ScriptedSolver::new(
        (0..4).map(|_| Ok(Satisfiability::Sat)),
        (0..4).map(|_| Ok(Validity::Contingent)),
    )
    .cancelling_at(0, token.clone());

    let (result, collected) = diagnostic::collect(|| {
        token.scope(|| {
            execute_with_solver(
                &definition,
                subject,
                budget_one(ExecutionBranchMode::ExploreAll, None),
                &solver,
            )
        })
    });

    assert!(
        !solver.transcript.borrow().is_empty(),
        "the step queried the solver"
    );
    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one cancelled leaf: {:#?}", result.leaves);
    };
    assert_eq!(leaf.halt_reason, HaltReason::Stopped(StopCause::Cancelled));
    assert_eq!(leaf.depth, 0);
    assert_eq!(
        leaf.diagnostics,
        [term_budget_exhausted(1), predicates_budget_exhausted(1)]
    );
    assert_eq!(
        collected,
        [term_budget_exhausted(1), predicates_budget_exhausted(1)]
    );
}

/// One rule whose right-hand side has two alternatives: exhaustion while constructing one
/// alternative belongs to that alternative's candidate, not to its sibling.
#[test]
fn a_right_hand_side_alternatives_own_work_stays_on_its_candidate() {
    let definition = be08_portable_definition(
        r#"
        symbol grow{}(SortK{}) : SortK{} [function{}()]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortK{}, R}(
                grow{}(X:SortK{}),
                \and{SortK{}}(grow{}(grow{}(X:SortK{})), \top{SortK{}}())
            )
        ) [label{}("grow"), simplification{}()]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(state{}(X:SortInt{}), \top{SortK{}}()),
            \or{SortK{}}(held{}(grow{}(tag{}(\dv{SortInt{}}("50")))), tag{}(\dv{SortInt{}}("10")))
        ) [label{}("either")]
        "#,
    );

    for mode in [ExecutionMode::All, ExecutionMode::Any] {
        let explored = execute_with_solver(
            &definition,
            be08_portable_subject(&definition),
            ExecutionOptions {
                mode,
                ..budget_one(ExecutionBranchMode::ExploreAll, None)
            },
            &satisfiable_solver(),
        );
        assert_eq!(explored.leaves.len(), 2, "{mode:?}: {:#?}", explored.leaves);
        // The alternative's step leaves no undefined sub-case, so it takes no reading.
        assert_eq!(
            leaf_ending_in(&explored, "held").diagnostics,
            lower_grow_work(&definition),
            "{mode:?}"
        );
        assert_eq!(
            leaf_with_term(&definition, &explored, r#"tag{}(\dv{SortInt{}}("10"))"#).diagnostics,
            [],
            "{mode:?}"
        );
    }

    let stopped = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        budget_one(ExecutionBranchMode::StopAtBranch, None),
        &satisfiable_solver(),
    );
    let [leaf] = stopped.leaves.as_slice() else {
        panic!("expected one branch leaf: {:#?}", stopped.leaves);
    };
    let HaltReason::Branch { branches, .. } = &leaf.halt_reason else {
        panic!("expected a branch leaf: {leaf:#?}");
    };
    let candidates = branches
        .iter()
        .map(|branch| branch.diagnostics.clone())
        .collect::<Vec<_>>();
    assert_eq!(candidates, [lower_grow_work(&definition), Vec::new()]);
}

const GROW_AND_MISSING: &str = r#"
    symbol grow{}(SortK{}) : SortK{} [function{}()]
    hooked-symbol missing{}(SortInt{}) : SortBool{}
        [function{}(), total{}(), hook{}("TEST.missing")]
    axiom{R} \implies{R}(
        \top{R}(),
        \equals{SortK{}, R}(
            grow{}(X:SortK{}),
            \and{SortK{}}(grow{}(grow{}(X:SortK{})), \top{SortK{}}())
        )
    ) [label{}("grow"), simplification{}()]
"#;

fn missing_hook() -> BackendDiagnostic {
    BackendDiagnostic::UnsupportedHookUnevaluated {
        hook: "TEST.missing".to_owned(),
        reason: UnsupportedHookReason::NotImplemented,
    }
}

/// A rule attempt that does not apply derives no successor, so its work is on no leaf, although
/// an enclosing collector sees it; a same-priority rule's candidate does not inherit it.
#[test]
fn a_non_applicable_attempts_work_is_on_no_path() {
    let definition = be08_portable_definition(&format!(
        "{GROW_AND_MISSING}{}",
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(state{}(X:SortInt{}), \top{SortK{}}()),
            held{}(grow{}(tag{}(\dv{SortInt{}}("50"))))
        ) [label{}("earlier"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \and{SortK{}}(
                    \equals{SortBool{}, SortK{}}(missing{}(X:SortInt{}), \dv{SortBool{}}("true")),
                    \equals{SortBool{}, SortK{}}(\dv{SortBool{}}("false"), \dv{SortBool{}}("true"))
                )
            ),
            done{}()
        ) [label{}("later"), priority{}("10")]
        "#
    ));

    let (result, collected) = diagnostic::collect(|| {
        execute_with_solver(
            &definition,
            be08_portable_subject(&definition),
            budget_one(ExecutionBranchMode::ExploreAll, None),
            &satisfiable_solver(),
        )
    });

    // `earlier`'s carried definedness leaves an undefined step, derived from its construction
    // only: `later` did not apply, and its work is on neither leaf.
    let [undefined, leaf] = result.leaves.as_slice() else {
        panic!(
            "expected an undefined step and one leaf: {:#?}",
            result.leaves
        );
    };
    assert!(
        matches!(&undefined.halt_reason, HaltReason::Trivial { rule_id: Some(rule), .. } if rule == "earlier")
    );
    assert_eq!(undefined.diagnostics, lower_grow_diagnostics(&definition));
    assert_eq!(leaf.diagnostics, lower_grow_diagnostics(&definition));
    assert!(collected.contains(&missing_hook()), "{collected:?}");
}

/// A rule attempt is one retraction scope: a report that an equation left a call unevaluated is
/// kept only while the attempt's outcome holds the call, wherever in the attempt the call was
/// dropped. `t(X)` stays unevaluated with a report (`tu`'s result variable is unbound) while the
/// `requires` of `decide` is simplified, and the solver then decides that `requires`. Decided
/// valid, the rule applies and its successor `done()` holds no `t`, so nothing is reported, as when
/// the simplifier decides it; refuted, the rule does not apply and the step derives nothing from
/// the attempt, so nothing is reported; left open, the successor and the remainder carry the
/// `requires`, so the report stays with them.
#[test]
fn a_rule_condition_the_solver_decides_reports_only_what_the_step_keeps() {
    let definition = be08_portable_definition(
        r#"
        symbol t{}(SortInt{}) : SortInt{} [function{}(), total{}()]
        axiom{R} \implies{R}(
            \and{R}(
                \equals{SortBool{}, R}(lt{}(Y:SortInt{}, X:SortInt{}), \dv{SortBool{}}("true")),
                \and{R}(\in{SortInt{}, R}(K0:SortInt{}, X:SortInt{}), \top{R}())
            ),
            \equals{SortInt{}, R}(t{}(K0:SortInt{}), \and{SortInt{}}(Y:SortInt{}, \top{SortInt{}}()))
        ) [label{}("tu")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(lt{}(t{}(X:SortInt{}), X:SortInt{}), \dv{SortBool{}}("true"))
            ),
            done{}()
        ) [label{}("decide")]
        "#,
    );
    let reported = |diagnostics: &[BackendDiagnostic]| {
        diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic, BackendDiagnostic::UndecidedCondition { rule_id, .. } if rule_id == "tu"))
    };
    for (validity, kept) in [
        (Validity::Valid, false),
        (Validity::Refuted, false),
        (Validity::Contingent, true),
    ] {
        let solver = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(validity.clone()),
        };
        let (result, collected) = diagnostic::collect(|| {
            execute_with_solver(
                &definition,
                be08_portable_subject(&definition),
                ExecutionOptions {
                    max_depth: 1,
                    ..ExecutionOptions::default()
                },
                &solver,
            )
        });
        let on_leaves = result
            .leaves
            .iter()
            .filter(|leaf| reported(&leaf.diagnostics))
            .count();
        if kept {
            let done = leaf_with_term(&definition, &result, "done{}()");
            assert!(
                reported(&done.diagnostics),
                "{validity:?}: {:#?}",
                result.leaves
            );
        } else {
            assert_eq!(on_leaves, 0, "{validity:?}: {:#?}", result.leaves);
            assert!(!reported(&collected), "{validity:?}: {collected:?}");
        }
    }
}

/// A rule (for `X < 0`) whose only right-hand side is refuted by its ensures after its
/// construction exhausted the budget produces no candidate: that work is on no candidate's path,
/// in particular not on a same-priority rule's candidate, nor, in the sequential step, on the
/// candidate the rule's remainder `X >= 0` feeds. Only an undefined step derives from it, and
/// the survivor, defined everywhere, leaves none.
#[test]
fn a_refuted_rules_work_is_not_shared_with_other_candidates() {
    let definition = be08_portable_definition(&format!(
        "{GROW_AND_MISSING}{}",
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            \and{SortK{}}(
                held{}(grow{}(tag{}(\dv{SortInt{}}("50")))),
                \equals{SortBool{}, SortK{}}(\dv{SortBool{}}("false"), \dv{SortBool{}}("true"))
            )
        ) [label{}("refuted"), priority{}("10")]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(state{}(X:SortInt{}), \top{SortK{}}()),
            tag{}(\dv{SortInt{}}("10"))
        ) [label{}("survivor"), priority{}("10")]
        "#
    ));

    for mode in [ExecutionMode::All, ExecutionMode::Any] {
        let (result, collected) = diagnostic::collect(|| {
            execute_with_solver(
                &definition,
                be08_portable_subject(&definition),
                ExecutionOptions {
                    mode,
                    ..budget_one(ExecutionBranchMode::ExploreAll, None)
                },
                &satisfiable_solver(),
            )
        });
        let survivor = leaf_with_term(&definition, &result, r#"tag{}(\dv{SortInt{}}("10"))"#);
        assert_eq!(survivor.diagnostics, [], "{mode:?}: {:#?}", result.leaves);
        assert!(
            collected.contains(&term_budget_exhausted(1)),
            "{mode:?}: the refuted construction did exhaust: {collected:?}"
        );
    }
}

/// A match split (a symbolic `KEQUAL.ite` in the subject) yields one application group per
/// branch, each with its own condition; only the branch whose condition exhausts the budget
/// carries the diagnostic, in the exploring and in the sequential step.
#[test]
fn a_match_splits_groups_carry_only_their_own_condition_work() {
    let definition = be08_portable_definition(
        r#"
        symbol hold{}(SortK{}, SortInt{}) : SortK{} [constructor{}(), total{}(), injective{}()]
        symbol kpred{}(SortK{}) : SortBool{} [function{}(), total{}(), no-evaluators{}()]
        symbol mk{}(SortInt{}) : SortK{} [function{}(), total{}()]
        hooked-symbol ite{}(SortBool{}, SortK{}, SortK{}) : SortK{}
            [function{}(), total{}(), hook{}("KEQUAL.ite")]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortK{}, R}(
                mk{}(\dv{SortInt{}}("1")),
                \and{SortK{}}(dotk{}(), \top{SortK{}}())
            )
        ) [label{}("mk-one"), simplification{}()]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortK{}, R}(
                mk{}(\dv{SortInt{}}("2")),
                \and{SortK{}}(expand{}(dotk{}()), \top{SortK{}}())
            )
        ) [label{}("mk-two"), simplification{}()]
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                hold{}(tag{}(N:SortInt{}), X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    kpred{}(mk{}(N:SortInt{})),
                    \dv{SortBool{}}("true")
                )
            ),
            tag{}(N:SortInt{})
        ) [label{}("guarded"), priority{}("10")]
        "#,
    );
    let subject = definition
        .admit_unverified(
            &parse_pattern(
                r#"hold{}(ite{}(B:SortBool{}, tag{}(\dv{SortInt{}}("1")), tag{}(\dv{SortInt{}}("2"))), X:SortInt{})"#,
            )
            .unwrap(),
            &[],
        )
        .internalize_pattern()
        .unwrap();

    let term = |source: &str| internal_term(&definition, source);
    let one = term(r#"tag{}(\dv{SortInt{}}("1"))"#);
    let two = term(r#"tag{}(\dv{SortInt{}}("2"))"#);
    let run = |mode| {
        let result = execute_with_solver(
            &definition,
            subject.clone(),
            ExecutionOptions {
                mode,
                ..budget_one(ExecutionBranchMode::ExploreAll, None)
            },
            &satisfiable_solver(),
        );
        result
            .leaves
            .iter()
            .map(|leaf| {
                let name = if leaf.pattern.term == one {
                    "one"
                } else if leaf.pattern.term == two {
                    "two"
                } else {
                    "remainder"
                };
                (name, leaf.diagnostics.clone())
            })
            .collect::<Vec<_>>()
    };

    // The remainder is built from both groups' conditions, so it depends on both. The
    // sequential step offers the second group what the first did not take, which is its whole
    // branch, so it has the same leaves.
    for mode in [ExecutionMode::All, ExecutionMode::Any] {
        assert_eq!(
            run(mode),
            [
                ("one", Vec::new()),
                ("two", vec![predicates_budget_exhausted(1)]),
                ("remainder", vec![predicates_budget_exhausted(1)]),
            ],
            "{mode:?}"
        );
    }
}

/// A candidate's own list keeps emission order across the units it depends on: the rule's
/// condition (an unevaluated hook) before its right-hand side's construction.
#[test]
fn a_candidates_diagnostics_keep_emission_order_across_units() {
    let definition = be08_portable_definition(&format!(
        "{GROW_AND_MISSING}{}",
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(missing{}(X:SortInt{}), \dv{SortBool{}}("true"))
            ),
            held{}(grow{}(tag{}(\dv{SortInt{}}("50"))))
        ) [label{}("guarded-grow"), priority{}("10")]
        "#
    ));

    let result = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        budget_one(ExecutionBranchMode::ExploreAll, None),
        &satisfiable_solver(),
    );

    let grown = leaf_ending_in(&result, "held");
    let mut expected = vec![applied_blocks_reading(), missing_hook()];
    expected.extend(lower_grow_work(&definition));
    assert_eq!(grown.diagnostics, expected);
}

/// A remainder a lower-priority group could not decide ends as a leaf with the simplification
/// error; the leaf carries the diagnostics of the remainder's path, which the higher-priority
/// branch does not share.
#[test]
fn an_undecided_remainder_leaf_carries_its_paths_diagnostics() {
    let rules = format!(
        "{LOWER_CONDITION_RULES}{}",
        r#"
        axiom{} \rewrites{SortK{}}(
            \and{SortK{}}(
                state{}(X:SortInt{}),
                \equals{SortBool{}, SortK{}}(
                    isIOInt{}(getc{}(\dv{SortInt{}}("0"))),
                    \dv{SortBool{}}("true")
                )
            ),
            done{}()
        ) [label{}("lower-error"), priority{}("60")]
        "#
    );
    let definition = be08_portable_definition(&rules);

    let result = execute_with_solver(
        &definition,
        be08_portable_subject(&definition),
        budget_one(ExecutionBranchMode::ExploreAll, None),
        &satisfiable_solver(),
    );

    let remainder = leaf_ending_in(&result, "state");
    assert!(
        matches!(remainder.halt_reason, HaltReason::Simplification(_)),
        "{remainder:#?}"
    );
    assert_eq!(remainder.diagnostics, [predicates_budget_exhausted(1)]);
    let first = leaf_with_term(&definition, &result, r#"tag{}(\dv{SortInt{}}("10"))"#);
    assert_eq!(first.diagnostics, []);
}

#[test]
fn execution_keeps_partial_simplification_and_records_budget_exhaustion() {
    let definition = definition(&long_requires_chain());
    let (result, diagnostics) = diagnostic::collect(|| {
        execute(
            &definition,
            subject(&definition, "value"),
            ExecutionOptions::default(),
        )
    });

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one execution leaf, found {:?}", result.leaves);
    };
    assert_eq!(leaf.depth, 0);
    assert!(matches!(
        leaf.halt_reason,
        HaltReason::Indeterminate(IndeterminateReason::Requires { ref rule_id, .. })
            if rule_id == "conditional"
    ));
    assert!(matches!(
        leaf.pattern.term.kind(),
        TermKind::Application { symbol, .. } if symbol.name.as_ref() == "wrap"
    ));
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::SimplificationBudgetExhausted {
            limit: DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
            subject: BudgetSubject::Predicates,
        }]
    );
    assert_eq!(leaf.diagnostics, diagnostics);
}

/// Stack bytes that one nesting level of the `size` recursion may use.
///
/// Simplifying `size` of a `concrete_chain` recurses once per cons cell, so
/// the native stack it needs is linear in the chain depth. This is the stated
/// per-level ceiling of that contract, at about 1.8 times the measured slope,
/// so that ordinary frame changes pass and a doubled frame fails.
///
/// Receipts (minimum passing thread stack found by bisection, one process per
/// size):
/// - opt-level 0 (commit `985e0086`): `simplify` alone at depths
///   256/512/1,024/2,048 needs 4,047/8,046/16,060/32,072 KiB, a slope of
///   15.6 KiB per level;
/// - opt-level 1 with debug assertions, the `dev` profile (commit `927b9ce6`):
///   1,152/4,188/16,332 KiB at depths 256/1,024/4,096, a slope of 3.95 KiB per
///   level;
/// - release (commit `985e0086`): 2,543/10,126 KiB at depths 1,024/4,096, a
///   slope of 2.47 KiB per level.
///
/// The ceiling follows the optimization level the crate is compiled at
/// (`build.rs`), which changes the frames several times over, whereas the
/// profiles that set each level fix whether debug assertions are on.
const STACK_BYTES_PER_RECURSION_LEVEL: usize = if cfg!(k_rust_opt_level = "0") {
    28 * 1024
} else if cfg!(k_rust_opt_level = "1") {
    7 * 1024
} else {
    4_608 // 4.5 KiB
};

/// Depth-independent stack of a recursion test thread: the test harness and
/// the frames below the first recursive call (measured intercept: about
/// 43 KiB at opt-level 0, 140 KiB at opt-level 1, 16 KiB in release).
const STACK_BASE_BYTES: usize = 256 * 1024;

/// Runs `body` on a thread whose stack is the stated linear bound for a
/// recursion `depth` levels deep; a stack overflow aborts the test process.
fn on_recursion_stack(name: &str, depth: usize, body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .name(name.into())
        .stack_size(STACK_BASE_BYTES + depth * STACK_BYTES_PER_RECURSION_LEVEL)
        .spawn(body)
        .expect("the regression thread should start")
        .join()
        .expect("the regression thread should complete");
}

/// Simplifies `size` of a chain `depth` cells deep and checks its value.
fn simplify_size_of_chain(
    definition: &BackendDefinition,
    stack: &Term,
    depth: usize,
) -> k_rust_backend::simplify::Simplification {
    let size = Term::application(
        definition.symbols()["size"].clone(),
        Vec::new(),
        vec![stack.clone()],
    );
    let simplified = crate::support::unstopped::simplify(
        definition,
        &size,
        SimplificationOptions {
            max_iterations: 4 * depth,
            ..SimplificationOptions::default()
        },
    )
    .expect("the request-level override should complete finite concrete recursion");
    assert_eq!(
        simplified.term,
        Term::raw_domain_value(Sort::simple("SortInt"), depth.to_string())
    );
    simplified
}

#[test]
fn deep_concrete_recursion_has_bounded_linear_productive_work() {
    on_recursion_stack(
        "deep-concrete-recursion",
        DEEP_CONCRETE_RECURSION_DEPTH,
        deep_concrete_recursion_has_bounded_linear_productive_work_inner,
    );
}

/// Depth of the chain in the work test; the `stackState` rewrite rule of
/// `deep_concrete_recursion_definition` requires `size` to be exactly this.
const DEEP_CONCRETE_RECURSION_DEPTH: usize = 1_024;

/// The stack of `size` recursion grows linearly with depth: depths N and 4N
/// each complete on a stack proportional to their depth under the same
/// per-level ceiling, so superlinear growth, or a frame that doubles, aborts.
#[test]
fn deep_concrete_recursion_stack_grows_linearly_with_depth() {
    const DEPTH: usize = 256;
    for depth in [DEPTH, 4 * DEPTH] {
        on_recursion_stack("concrete-recursion-stack-growth", depth, move || {
            let definition = deep_concrete_recursion_definition();
            let stack = concrete_chain(&definition, depth);
            simplify_size_of_chain(&definition, &stack, depth);
        });
    }
}

fn deep_concrete_recursion_has_bounded_linear_productive_work_inner() {
    const DEPTH: usize = DEEP_CONCRETE_RECURSION_DEPTH;
    const OVERRIDE: usize = 4 * DEPTH;

    let definition = deep_concrete_recursion_definition();
    let stack = concrete_chain(&definition, DEPTH);
    let simplified = simplify_size_of_chain(&definition, &stack, DEPTH);

    assert_eq!(simplified.applied_rules.len(), 2 * DEPTH + 1);
    assert_eq!(
        simplified
            .applied_rules
            .iter()
            .filter(|rule| rule.as_str() == "size-cons")
            .count(),
        DEPTH
    );
    assert_eq!(
        simplified
            .applied_rules
            .iter()
            .filter(|rule| rule.as_str() == "builtin:INT.add")
            .count(),
        DEPTH
    );
    assert_eq!(
        simplified
            .applied_rules
            .iter()
            .filter(|rule| rule.as_str() == "size-unit")
            .count(),
        1
    );

    let subject = Pattern {
        term: Term::application(
            definition.symbols()["stackState"].clone(),
            Vec::new(),
            vec![stack],
        ),
        constraints: Vec::new(),
    };
    let exhausted = execute(&definition, subject.clone(), ExecutionOptions::default());
    let [leaf] = exhausted.leaves.as_slice() else {
        panic!(
            "expected one exhausted execution leaf, found {:?}",
            exhausted.leaves
        );
    };
    assert_not_iteration_limit(&leaf.halt_reason);

    let completed = execute(
        &definition,
        subject,
        ExecutionOptions {
            max_simplification_iterations: OVERRIDE,
            ..ExecutionOptions::default()
        },
    );
    let [leaf] = completed.leaves.as_slice() else {
        panic!(
            "expected one completed execution leaf, found {:?}",
            completed.leaves
        );
    };
    assert_eq!(leaf.depth, 1);
    assert_eq!(leaf.halt_reason, HaltReason::Stuck);
    assert_eq!(written_value(&leaf.pattern.term), Some("done"));
}

/// Two ground function definitions whose evaluation never reaches a value and never runs
/// out of iteration budget before it runs out of stack: `down(N) = 1 +Int down(N +Int 1)`
/// recurses in the term, and `h(N) = 0 requires h(N +Int 1) ==Int 0` recurses through the
/// condition of its only equation, where every condition starts a fresh iteration budget.
/// Every step of either is a determined ground function step, which the budget does not count.
/// `go-down` and `go-nest` expose `down(N)` and `h(N)` to the simplifier after one rewrite step.
fn stack_exhaustion_definition() -> BackendDefinition {
    definition(
        r#"
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-symbol intAdd{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), total{}(), hook{}("INT.add")]
            hooked-symbol intEq{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.eq")]
            symbol down{}(SortInt{}) : SortInt{} [function{}()]
            symbol h{}(SortInt{}) : SortInt{} [function{}()]
            symbol startNest{}(SortInt{}) : SortC{}
                [constructor{}(), functional{}(), injective{}()]
            symbol startDown{}(SortInt{}) : SortC{}
                [constructor{}(), functional{}(), injective{}()]
            symbol kbox{}(SortInt{}) : SortC{}
                [constructor{}(), functional{}(), injective{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, N:SortInt{}), \top{R}())),
                \equals{SortInt{}, R}(
                    down{}(X0:SortInt{}),
                    \and{SortInt{}}(
                        intAdd{}(
                            \dv{SortInt{}}("1"),
                            down{}(intAdd{}(N:SortInt{}, \dv{SortInt{}}("1")))
                        ),
                        \top{SortInt{}}()
                    )
                )
            ) [label{}("down")]
            axiom{R} \implies{R}(
                \and{R}(
                    \equals{SortBool{}, R}(
                        intEq{}(h{}(intAdd{}(N:SortInt{}, \dv{SortInt{}}("1"))), \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    ),
                    \and{R}(\in{SortInt{}, R}(X0:SortInt{}, N:SortInt{}), \top{R}())
                ),
                \equals{SortInt{}, R}(
                    h{}(X0:SortInt{}),
                    \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}())
                )
            ) [label{}("h-nest")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(startNest{}(N:SortInt{}), \top{SortC{}}()),
                kbox{}(h{}(N:SortInt{}))
            ) [label{}("go-nest")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(startDown{}(N:SortInt{}), \top{SortC{}}()),
                kbox{}(down{}(N:SortInt{}))
            ) [label{}("go-down")]
            "#,
    )
}

fn int_application(definition: &BackendDefinition, symbol: &str, value: i64) -> Term {
    Term::application(
        definition.symbols()[symbol].clone(),
        Vec::new(),
        vec![Term::raw_domain_value(
            Sort::simple("SortInt"),
            value.to_string(),
        )],
    )
}

/// Run `body` on a fresh thread with `stack_size` bytes of stack and return its result; a
/// native stack overflow would abort the test process instead.
fn on_thread_with_stack<T: Send + 'static>(
    name: &str,
    stack_size: usize,
    body: impl FnOnce() -> T + Send + 'static,
) -> T {
    // Each body recurses without end until the simplifier's stack runs out: the thread's and the
    // segments of the budget beyond it. The default budget, 1 GiB, would commit that much stack
    // per test; 16 MiB still takes the recursion onto a segment before it stops.
    std::thread::Builder::new()
        .name(name.into())
        .stack_size(stack_size)
        .spawn(move || k_rust_backend::nesting::with_simplification_stack_budget(16 << 20, body))
        .expect("the regression thread should start")
        .join()
        .expect("the regression thread should complete")
}

#[test]
fn unbounded_non_tail_recursion_reports_an_exhausted_stack() {
    let result = on_thread_with_stack("down-unbounded", 64 * 1024 * 1024, || {
        let definition = stack_exhaustion_definition();
        k_rust_backend::simplify::simplify(
            &definition,
            &int_application(&definition, "down", 0),
            SimplificationOptions::unbounded(),
        )
        .map_err(Stop::into_cause)
    });
    // The stop is the outer layer: no simplification and no failure of it exists.
    assert!(
        matches!(result, Err(StopCause::StackExhausted(_))),
        "{result:?}"
    );
}

#[test]
fn an_embedder_sized_thread_reports_an_exhausted_stack() {
    // A 2 MiB thread is the Rust default for spawned threads and the size of an ordinary
    // embedder's worker; the guard reads the bounds of whatever thread runs the simplifier.
    let result = on_thread_with_stack("down-2mib", 2 * 1024 * 1024, || {
        let definition = stack_exhaustion_definition();
        k_rust_backend::simplify::simplify(
            &definition,
            &int_application(&definition, "down", 0),
            SimplificationOptions::unbounded(),
        )
        .map_err(Stop::into_cause)
    });
    // The stop is the outer layer: no simplification and no failure of it exists.
    assert!(
        matches!(result, Err(StopCause::StackExhausted(_))),
        "{result:?}"
    );
}

#[test]
fn stack_exhaustion_in_an_equation_condition_ends_execution_with_the_error() {
    // Each evaluation of `h`'s condition starts a fresh iteration budget, so only the stack
    // bounds the nesting. The condition fallback must not decide the unsimplified condition:
    // that would block the equation and report a silent `Stuck` with `h(0)` unevaluated.
    let result = on_thread_with_stack("nest-default", 64 * 1024 * 1024, || {
        let definition = stack_exhaustion_definition();
        execute(
            &definition,
            Pattern {
                term: int_application(&definition, "startNest", 0),
                constraints: Vec::new(),
            },
            ExecutionOptions::default(),
        )
    });
    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one leaf, found {:?}", result.leaves);
    };
    assert!(
        matches!(
            leaf.halt_reason,
            HaltReason::Stopped(StopCause::StackExhausted(_))
        ),
        "{:?}",
        leaf.halt_reason
    );
}

#[test]
fn divergent_ground_recursion_at_the_default_budget_ends_with_an_exhausted_stack() {
    // Every step of `down(0)` is a determined ground function step, so the default iteration
    // budget does not cut it into a `Stuck` state with `down` unevaluated; the thread's stack
    // bounds the recursion and execution reports that as the state's error.
    let result = on_thread_with_stack("down-default", 64 * 1024 * 1024, || {
        let definition = stack_exhaustion_definition();
        execute(
            &definition,
            Pattern {
                term: int_application(&definition, "startDown", 0),
                constraints: Vec::new(),
            },
            ExecutionOptions::default(),
        )
    });
    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one leaf, found {:?}", result.leaves);
    };
    assert!(
        matches!(
            leaf.halt_reason,
            HaltReason::Stopped(StopCause::StackExhausted(_))
        ),
        "{:?}",
        leaf.halt_reason
    );
}

#[test]
fn rule_requires_budget_exhaustion_is_not_a_simplification_error() {
    let definition = definition(
        r#"
            symbol expand{}(SortS{}) : SortS{} [function{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    expand{}(X:SortS{}),
                    \and{SortS{}}(
                        expand{}(expand{}(X:SortS{})),
                        \top{SortS{}}()
                    )
                )
            ) [label{}("expand"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \equals{SortS{}, SortC{}}(
                        expand{}(X:SortS{}),
                        X:SortS{}
                    )
                ),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("conditional")]
            "#,
    );

    let result = execute(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions {
            max_simplification_iterations: 1,
            ..ExecutionOptions::default()
        },
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!(
            "expected one failed rule attempt, found {:?}",
            result.leaves
        );
    };
    assert_not_iteration_limit(&leaf.halt_reason);
}

/// How `size` is defined in `equation_requires_budget_definition`.
#[derive(Clone, Copy)]
enum SizeEquations {
    /// Function equations: each step over a ground chain is a determined step of the
    /// definition's own computation, which the iteration budget does not count.
    Function,
    /// `simplification{}()` equations, which the iteration budget bounds.
    Simplification,
}

/// The end of the `cons` chain in `equation_requires_budget_subject`.
#[derive(Clone, Copy)]
enum ChainTail {
    /// `nil`: the chain is ground.
    Nil,
    /// The variable `WS:SortStack`: every `size` redex on the chain is symbolic.
    Symbolic,
}

/// A `cons` chain, `size` as equations of the kind `size`, and a function `prepare` whose two
/// equations carry `size(S) >=Int 1024` and `size(S) <Int 1024` in their `requires`; the rewrite
/// rule `dispatch` exposes `prepare(S)` to the simplifier. Evaluating `size` over the chain is one
/// lineage as long as the chain, so whenever the budget counts its steps, the budget decides
/// whether either `requires` is decided.
fn equation_requires_budget_definition(size: SizeEquations) -> BackendDefinition {
    let size_equations = match size {
        SizeEquations::Function => {
            r#"
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \and{R}(\in{SortStack{}, R}(X0:SortStack{}, nil{}()), \top{R}())),
                \equals{SortInt{}, R}(
                    size{}(X0:SortStack{}),
                    \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}())
                )
            ) [label{}("size-nil")]
            axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(
                        \in{SortStack{}, R}(X0:SortStack{}, cons{}(H:SortInt{}, T:SortStack{})),
                        \top{R}()
                    )
                ),
                \equals{SortInt{}, R}(
                    size{}(X0:SortStack{}),
                    \and{SortInt{}}(
                        intAdd{}(\dv{SortInt{}}("1"), size{}(T:SortStack{})),
                        \top{SortInt{}}()
                    )
                )
            ) [label{}("size-cons")]
            "#
        }
        SizeEquations::Simplification => {
            r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortInt{}, R}(
                    size{}(nil{}()),
                    \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}())
                )
            ) [label{}("size-nil"), simplification{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortInt{}, R}(
                    size{}(cons{}(H:SortInt{}, T:SortStack{})),
                    \and{SortInt{}}(
                        intAdd{}(\dv{SortInt{}}("1"), size{}(T:SortStack{})),
                        \top{SortInt{}}()
                    )
                )
            ) [label{}("size-cons"), simplification{}()]
            "#
        }
    };
    definition(
        &r#"
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            sort SortStack{} []
            symbol nil{}() : SortStack{} [constructor{}(), total{}()]
            symbol cons{}(SortInt{}, SortStack{}) : SortStack{} [constructor{}(), total{}()]
            hooked-symbol intAdd{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), total{}(), hook{}("INT.add")]
            hooked-symbol intGe{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.ge")]
            hooked-symbol intLt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.lt")]
            symbol size{}(SortStack{}) : SortInt{} [function{}(), total{}()]
            symbol prepare{}(SortStack{}) : SortC{} [function{}()]
            symbol stackState{}(SortStack{}) : SortC{} [constructor{}(), functional{}(), injective{}()]
            axiom{R} \exists{R}(Val:SortStack{}, \equals{SortStack{}, R}(Val:SortStack{}, nil{}())) []
            axiom{R} \exists{R}(Val:SortStack{}, \equals{SortStack{}, R}(Val:SortStack{}, cons{}(K0:SortInt{}, K1:SortStack{}))) []
            axiom{R} \exists{R}(Val:SortC{}, \equals{SortC{}, R}(Val:SortC{}, stackState{}(K0:SortStack{}))) []
            SIZE_EQUATIONS
            axiom{R} \implies{R}(
                \and{R}(
                    \equals{SortBool{}, R}(
                        intGe{}(size{}(S:SortStack{}), \dv{SortInt{}}("1024")),
                        \dv{SortBool{}}("true")
                    ),
                    \and{R}(\in{SortStack{}, R}(X0:SortStack{}, S:SortStack{}), \top{R}())
                ),
                \equals{SortC{}, R}(
                    prepare{}(X0:SortStack{}),
                    \and{SortC{}}(done{}(\dv{SortS{}}("overflow")), \top{SortC{}}())
                )
            ) [label{}("prepare-overflow")]
            axiom{R} \implies{R}(
                \and{R}(
                    \equals{SortBool{}, R}(
                        intLt{}(size{}(S:SortStack{}), \dv{SortInt{}}("1024")),
                        \dv{SortBool{}}("true")
                    ),
                    \and{R}(\in{SortStack{}, R}(X0:SortStack{}, S:SortStack{}), \top{R}())
                ),
                \equals{SortC{}, R}(
                    prepare{}(X0:SortStack{}),
                    \and{SortC{}}(done{}(\dv{SortS{}}("ok")), \top{SortC{}}())
                )
            ) [label{}("prepare-ok")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(stackState{}(S:SortStack{}), \top{SortC{}}()),
                prepare{}(S:SortStack{})
            ) [label{}("dispatch")]
            "#
        .replace("SIZE_EQUATIONS", size_equations),
    )
}

fn equation_requires_budget_subject(
    definition: &BackendDefinition,
    depth: usize,
    tail: ChainTail,
) -> Pattern {
    let mut stack = match tail {
        ChainTail::Nil => {
            Term::application(definition.symbols()["nil"].clone(), Vec::new(), Vec::new())
        }
        ChainTail::Symbolic => Term::variable(Variable::new("WS", Sort::simple("SortStack"))),
    };
    for index in 0..depth {
        stack = Term::application(
            definition.symbols()["cons"].clone(),
            Vec::new(),
            vec![
                Term::raw_domain_value(Sort::simple("SortInt"), index.to_string()),
                stack,
            ],
        );
    }
    Pattern {
        term: Term::application(
            definition.symbols()["stackState"].clone(),
            Vec::new(),
            vec![stack],
        ),
        constraints: Vec::new(),
    }
}

/// The execution of `equation_requires_budget_definition` on a chain of `depth` elements, with
/// the diagnostics it emitted and the counters it moved.
struct EquationRequiresRun {
    result: ExecutionResult,
    diagnostics: Vec<BackendDiagnostic>,
    counters: k_rust_kore::measure::Snapshot,
    /// The first sentence of each `prepare` equation's axiom, by its id.
    prepare_origins: Vec<(&'static str, Option<RuleOrigin>)>,
}

impl EquationRequiresRun {
    fn prepare_origin(&self, rule_id: &str) -> Option<RuleOrigin> {
        self.prepare_origins
            .iter()
            .find(|(id, _)| *id == rule_id)
            .map(|(_, origin)| origin.clone())
            .expect("a prepare equation")
    }
}

fn run_equation_requires_budget(
    size: SizeEquations,
    tail: ChainTail,
    depth: usize,
    max_simplification_iterations: usize,
) -> EquationRequiresRun {
    // The chain is a deep constructor term and `size` recurses once per element. Run on the
    // 64 MiB stack the CLI and RPC workers use, or more for chains whose recursion needs it
    // unoptimized (opt-level 0, the `debugging` profile; about 16 KiB of stack per level).
    let stack_size = (64 * 1024 * 1024).max(depth * 32 * 1024);
    on_thread_with_stack("equation-requires-budget", stack_size, move || {
        let definition = equation_requires_budget_definition(size);
        let subject = equation_requires_budget_subject(&definition, depth, tail);
        let before = snapshot();
        let (result, diagnostics) = diagnostic::collect(|| {
            execute(
                &definition,
                subject,
                ExecutionOptions {
                    max_simplification_iterations,
                    ..ExecutionOptions::default()
                },
            )
        });
        let counters = snapshot().delta(&before);
        EquationRequiresRun {
            result,
            diagnostics,
            counters,
            prepare_origins: ["prepare-ok", "prepare-overflow"]
                .into_iter()
                .map(|id| (id, first_origin(&definition, id)))
                .collect(),
        }
    })
}

/// `dispatch` rewrites to the unevaluated partial `prepare(S)`: its successor carries
/// `\ceil(prepare(S))`, and the instances where that fails are reported first. The run has no
/// solver, so nothing shows that those instances exist: their leaf ends `Indeterminate` for the
/// missing solver, naming `dispatch`, never a `Trivial` undefined step.
fn assert_indeterminate_on_unevaluated_prepare(result: &ExecutionResult) {
    let [undefined, leaf] = result.leaves.as_slice() else {
        panic!(
            "expected an undecided undefined part and one execution leaf, found {:?}",
            result.leaves
        );
    };
    assert!(
        matches!(
            &undefined.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::Smt {
                rule_id,
                error: SmtError::Unavailable,
            }) if rule_id == "dispatch"
        ),
        "{undefined:?}"
    );
    assert!(
        matches!(undefined.pattern.constraints.as_slice(), [Predicate::Not(inner)] if matches!(**inner, Predicate::Ceil(_))),
        "{undefined:?}"
    );
    assert_eq!(leaf.depth, 1);
    assert!(matches!(leaf.halt_reason, HaltReason::Indeterminate(_)));
    assert!(
        matches!(
            leaf.pattern.term.kind(),
            TermKind::Application { symbol, .. } if symbol.name.as_ref() == "prepare"
        ),
        "expected prepare to stay unevaluated, found {:?}",
        leaf.pattern.term
    );
}

/// The reading a default run of `equation_requires_budget_definition` records where it decides a
/// `prepare` instance held: the instance binds `S` to the chain, a term of constructors (`cons`,
/// `nil`) written with their one-value sentences (form F1), and `S` stands in its `requires`
/// (`size(S)`), which is decided with the chain written for `S`. Using the instance rests on the
/// chain denoting one element, kk:t400-ctor-functional's `one-value` (ruling a8 (ii), the
/// equation-instance site), not on a budget. Where the budget leaves both instances undecided,
/// no instance is used and nothing rests on the count: the run records no reading
/// ([`assert_records_no_count`]).
fn budget_run_reading() -> BackendDiagnostic {
    BackendDiagnostic::ParameterReading(crate::support::ONE_VALUE)
}

/// Asserts [`budget_run_reading`] is not among `diagnostics`: an undecided instance asks nothing
/// of the counts it owes (ruling a8, the equation-instance site). The contrast is
/// `equation_requires_within_budget_emits_no_exhaustion`, the same chain and equations within
/// budget, where `prepare-ok`'s instance holds and the run records the reading.
fn assert_records_no_count(diagnostics: &[BackendDiagnostic]) {
    assert!(
        !diagnostics.contains(&budget_run_reading()),
        "an undecided instance records no t400 reading: {diagnostics:?}"
    );
}

/// The diagnostics are exactly one budget exhaustion over `Predicates` for each `prepare`
/// equation, each qualified by the equation it left unapplied, and no reading
/// ([`assert_records_no_count`]); the repeated attempts on the same redex report the same fact
/// once.
fn assert_only_prepare_exhaustions(run: &EquationRequiresRun, limit: usize) {
    assert_records_no_count(&run.diagnostics);
    let diagnostics = run.diagnostics.as_slice();
    let exhaustion = BackendDiagnostic::SimplificationBudgetExhausted {
        limit,
        subject: BudgetSubject::Predicates,
    };
    let qualified = |rule_id: &str| {
        [
            exhaustion.clone(),
            BackendDiagnostic::RuleConditionUnsimplified {
                rule_id: rule_id.to_owned(),
                origin: run.prepare_origin(rule_id),
                limit,
            },
        ]
    };
    let overflow_first = [qualified("prepare-overflow"), qualified("prepare-ok")].concat();
    let ok_first = [qualified("prepare-ok"), qualified("prepare-overflow")].concat();
    assert!(
        diagnostics == overflow_first.as_slice() || diagnostics == ok_first.as_slice(),
        "diagnostics: {diagnostics:?}"
    );
}

#[test]
fn equation_requires_budget_exhaustion_is_diagnosed_and_keeps_the_halt() {
    let run = run_equation_requires_budget(SizeEquations::Simplification, ChainTail::Nil, 64, 1);

    assert_indeterminate_on_unevaluated_prepare(&run.result);
    assert_only_prepare_exhaustions(&run, 1);
    // The single leaf's path emitted every diagnostic; it records each distinct one once, so the
    // budget exhaustion the two qualified rules share appears once, before both qualifiers.
    let mut path = Vec::new();
    for diagnostic in &run.diagnostics {
        if !path.contains(diagnostic) {
            path.push(diagnostic.clone());
        }
    }
    assert_eq!(path.len(), 3, "{path:?}");
    // The step that reached it left an undefined sub-case beside it (`leaves[0]`, where
    // `\ceil(prepare(S))` fails), whose right-hand side may have no value and whose instances no
    // solver refutes: it took `applied-blocks`, recorded first. The leaf's path records no
    // [`budget_run_reading`] either.
    path.insert(0, applied_blocks_reading());
    assert_eq!(run.result.leaves[1].diagnostics, path);
}

#[test]
fn equation_requires_exhaustion_at_the_default_budget_is_diagnosed() {
    // With `size` as simplification rules, a 1,024-element chain needs more than the default
    // lineage budget to evaluate `size`, so neither `requires` is decided and `prepare` stays
    // unevaluated; the diagnostic is the only observable difference from a genuinely open
    // condition.
    let run = run_equation_requires_budget(
        SizeEquations::Simplification,
        ChainTail::Nil,
        1_024,
        DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
    );

    assert_indeterminate_on_unevaluated_prepare(&run.result);
    assert_only_prepare_exhaustions(&run, DEFAULT_MAX_SIMPLIFICATION_ITERATIONS);
}

#[test]
fn equation_requires_within_budget_emits_no_exhaustion() {
    let run = run_equation_requires_budget(
        SizeEquations::Simplification,
        ChainTail::Nil,
        64,
        DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
    );

    assert_prepare_evaluates_to(&run.result, "ok");
    assert_eq!(run.diagnostics, [budget_run_reading()]);
}

fn assert_prepare_evaluates_to(result: &ExecutionResult, expected: &str) {
    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one execution leaf, found {:?}", result.leaves);
    };
    assert_eq!(leaf.depth, 1);
    assert_eq!(leaf.halt_reason, HaltReason::Stuck);
    assert!(
        written_value(&leaf.pattern.term) == Some(expected),
        "expected prepare to evaluate to {expected}, found {:?}",
        leaf.pattern.term
    );
}

/// Ground function evaluation longer than the default budget runs to its value: the `requires`
/// of both `prepare` equations are decided, no budget exhaustion is reported, and the work stays
/// linear in the chain (a generous family bound, not a count).
fn assert_ground_function_requires_run_to_their_value(depth: usize) {
    let run = run_equation_requires_budget(
        SizeEquations::Function,
        ChainTail::Nil,
        depth,
        DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
    );

    assert_prepare_evaluates_to(&run.result, "overflow");
    assert_eq!(run.diagnostics, [budget_run_reading()]);
    let bound = 4 * depth as u64 + 64;
    for counter in [Counter::SimplifyRounds, Counter::SimplifyEquationAttempts] {
        let observed = run.counters.get(counter);
        eprintln!("depth {depth}: {counter:?} = {observed} (bound {bound})");
        assert!(
            observed <= bound,
            "{counter:?} = {observed} exceeds the linear bound {bound} at depth {depth}"
        );
    }
}

#[test]
fn ground_function_requires_longer_than_the_default_budget_are_decided() {
    assert_ground_function_requires_run_to_their_value(1_024);
}

#[test]
fn ground_function_requires_far_longer_than_the_default_budget_are_decided() {
    assert_ground_function_requires_run_to_their_value(8_192);
}

#[test]
fn symbolic_function_recursion_still_stops_at_the_budget() {
    // Over a symbolic tail every `size` redex has a variable, so its unfolding is the
    // simplifier's own strategy and the budget still cuts it, with the diagnostic.
    let run = run_equation_requires_budget(
        SizeEquations::Function,
        ChainTail::Symbolic,
        1_024,
        DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
    );

    assert_indeterminate_on_unevaluated_prepare(&run.result);
    assert_only_prepare_exhaustions(&run, DEFAULT_MAX_SIMPLIFICATION_ITERATIONS);
}

#[test]
fn terminal_rule_keeps_a_partial_result_after_budget_exhaustion() {
    let definition = definition(
        r#"
            symbol expand{}(SortS{}) : SortS{} [function{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    expand{}(X:SortS{}),
                    \and{SortS{}}(
                        expand{}(expand{}(X:SortS{})),
                        \top{SortS{}}()
                    )
                )
            ) [label{}("expand"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(expand{}(X:SortS{}))
            ) [label{}("stop")]
            "#,
    );

    let result = execute(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions {
            max_simplification_iterations: 1,
            terminal_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
    );

    // `expand` is partial, so the instances where `expand(X)` is undefined would be an undefined
    // step, but the run has no solver to show they exist: their leaf ends `Indeterminate` for
    // the missing solver, naming `stop`. The terminal rule still stops the one successor.
    let [undefined, leaf] = result.leaves.as_slice() else {
        panic!(
            "expected an undecided undefined part and one failed terminal result, found {:?}",
            result.leaves
        );
    };
    assert!(
        matches!(
            &undefined.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::Smt {
                rule_id,
                error: SmtError::Unavailable,
            }) if rule_id == "stop"
        ),
        "{undefined:?}"
    );
    assert_not_iteration_limit(&leaf.halt_reason);
}

#[test]
fn stopped_branch_keeps_partial_successors_after_budget_exhaustion() {
    let definition = definition(
        r#"
            symbol expand{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    expand{}(X:SortS{}),
                    \and{SortS{}}(
                        expand{}(expand{}(X:SortS{})),
                        \top{SortS{}}()
                    )
                )
            ) [label{}("expand"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("left"))
            ) [label{}("left")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(expand{}(X:SortS{}))
            ) [label{}("middle")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("right"))
            ) [label{}("right")]
            "#,
    );
    let initial = subject(&definition, "value");

    let result = execute(
        &definition,
        initial.clone(),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            max_simplification_iterations: 1,
            ..ExecutionOptions::default()
        },
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one branch-point leaf, found {:?}", result.leaves);
    };
    assert_eq!(leaf.depth, 0);
    assert_eq!(leaf.pattern, initial);
    assert_not_iteration_limit(&leaf.halt_reason);
}

#[test]
fn execution_preserves_user_log_effects() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortK{} []
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), total{}(), hook{}("IO.logString")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = definition
        .admit_unverified(
            &parse_pattern(r#"log{}(\dv{SortString{}}("one line"))"#).unwrap(),
            &[],
        )
        .internalize_term()
        .unwrap();

    let result = execute(
        &definition,
        Pattern {
            term: initial,
            constraints: Vec::new(),
        },
        ExecutionOptions::default(),
    );

    assert_eq!(result.effects, [BuiltinEffect::UserLog("one line".into())]);
    assert_eq!(result.leaves[0].effects, result.effects);
    assert!(matches!(
        result.leaves[0].pattern.term.kind(),
        TermKind::Application { symbol, .. } if symbol.name.as_ref() == "dotk"
    ));
}

#[test]
fn builtin_effect_observer_is_observational() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortK{} []
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), total{}(), hook{}("IO.logString")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = Pattern {
        term: definition
            .admit_unverified(
                &parse_pattern(r#"log{}(\dv{SortString{}}("one line"))"#).unwrap(),
                &[],
            )
            .internalize_term()
            .unwrap(),
        constraints: Vec::new(),
    };
    let expected = execute(&definition, initial.clone(), ExecutionOptions::default());
    let mut observed = Vec::new();
    let actual = execute_with_solver_and_observer(
        &definition,
        initial,
        ExecutionOptions::default(),
        &NoSolver,
        |effect| observed.push(effect.clone()),
    );

    assert_eq!(actual, expected);
    assert_eq!(observed, actual.effects);
}

#[test]
fn execution_interrupts_native_hooks_at_the_step_deadline() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                hooked-symbol pow{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.pow")]
                symbol state{}(SortInt{}) : SortState{} [constructor{}()]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = definition
        .admit_unverified(
            &parse_pattern(r#"state{}(pow{}(\dv{SortInt{}}("2"), \dv{SortInt{}}("10")))"#).unwrap(),
            &[],
        )
        .internalize_pattern()
        .unwrap();

    let result = execute(
        &definition,
        initial,
        ExecutionOptions {
            step_timeout: Some(Duration::ZERO),
            ..ExecutionOptions::default()
        },
    );

    assert!(matches!(
        result.leaves.as_slice(),
        [ExecutionLeaf {
            halt_reason: HaltReason::Stopped(StopCause::Deadline(StepTimeoutMode::Manual(timeout))),
            ..
        }] if timeout.is_zero()
    ));
}

/// `f(X)` rewrites to `pos` if `X >Int 0` and to `nonpos` if `X <=Int 0`, and `go` rewrites to
/// `f(1 <<Int 2^20)`, whose result is above the size bound: the backend leaves the application
/// unevaluated. Its value is positive, so `f` of it has one successor, `pos`; a solver that
/// cannot decide either condition (`<<Int` has no interpreted SMT encoding) would let both rules
/// fire. A step whose conditions carry the application undecided halts on its subject with the
/// unsupported-hook error instead. A state may carry one through steps that do not depend on
/// its value (`g(X) => pos`), but a run does not end on one (`h` has no rule): that state halts
/// with the error instead of being reported stuck.
fn size_bound_branching_definition() -> BackendDefinition {
    definition(
        r#"
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-symbol shl{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), hook{}("INT.shl")]
            hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.gt")]
            hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.le")]
            sort SortState{} []
            symbol go{}() : SortState{} [constructor{}(), total{}()]
            symbol f{}(SortInt{}) : SortState{} [constructor{}(), total{}()]
            symbol pos{}() : SortState{} [constructor{}(), total{}()]
            symbol nonpos{}() : SortState{} [constructor{}(), total{}()]
            symbol g{}(SortInt{}) : SortState{} [constructor{}(), total{}()]
            symbol h{}(SortInt{}) : SortState{} [constructor{}(), total{}()]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(g{}(X:SortInt{}), \top{SortState{}}()),
                pos{}()
            ) [label{}("discard")]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(go{}(), \top{SortState{}}()),
                f{}(shl{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("16777216")))
            ) [label{}("go")]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(
                    f{}(X:SortInt{}),
                    \equals{SortBool{}, SortState{}}(
                        gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                pos{}()
            ) [label{}("pos")]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(
                    f{}(X:SortInt{}),
                    \equals{SortBool{}, SortState{}}(
                        leInt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                nonpos{}()
            ) [label{}("nonpos")]
            "#,
    )
}

#[test]
fn a_run_neither_branches_nor_ends_on_a_result_above_the_size_bound() {
    let definition = size_bound_branching_definition();
    let undeciding = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let subject = |source: &str| Pattern {
        term: internal_term(&definition, source),
        constraints: Vec::new(),
    };
    let refused = |error: &SimplificationError| {
        matches!(
            error,
            SimplificationError::UnsupportedHook {
                hook,
                reason: UnsupportedHookReason::ResultTooLarge { .. },
                ..
            } if hook == "INT.shl"
        )
    };
    let too_large = r#"f{}(shl{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("16777216")))"#;

    // The state `go` rewrites to carries the application into both rules' conditions.
    let execution = execute_with_solver(
        &definition,
        subject("go{}()"),
        ExecutionOptions::default(),
        &undeciding,
    );
    assert!(
        matches!(
            execution.leaves.as_slice(),
            [ExecutionLeaf {
                pattern,
                halt_reason: HaltReason::Simplification(error),
                ..
            }] if pattern.term == internal_term(&definition, too_large) && refused(error)
        ),
        "{execution:#?}"
    );
    // Both rules' conditions would carry it, undecided: the step halts instead of branching.
    let carried = subject(too_large);
    let result = rewrite_step_with_solver(
        &definition,
        &carried,
        &mut FreshCounter::default(),
        &undeciding,
    );
    assert!(
        matches!(&result, RewriteResult::Simplification { pattern, error }
            if pattern == &carried && refused(error)),
        "{result:#?}"
    );
    // So an execution from it halts there, with no leaf for either branch.
    let execution = execute_with_solver(
        &definition,
        carried,
        ExecutionOptions::default(),
        &undeciding,
    );
    assert!(
        matches!(
            execution.leaves.as_slice(),
            [ExecutionLeaf {
                halt_reason: HaltReason::Simplification(error),
                ..
            }] if refused(error)
        ),
        "{execution:#?}"
    );
    // A step that discards the value goes ahead; a state that would end the run does not.
    let execution = execute_with_solver(
        &definition,
        subject(r#"g{}(shl{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("16777216")))"#),
        ExecutionOptions::default(),
        &undeciding,
    );
    assert!(
        matches!(
            execution.leaves.as_slice(),
            [ExecutionLeaf { pattern, halt_reason: HaltReason::Stuck, .. }]
                if pattern.term == internal_term(&definition, "pos{}()")
        ),
        "{execution:#?}"
    );
    let ending = subject(r#"h{}(shl{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("16777216")))"#);
    let result = rewrite_step_with_solver(
        &definition,
        &ending,
        &mut FreshCounter::default(),
        &undeciding,
    );
    assert!(
        matches!(&result, RewriteResult::Simplification { pattern, error }
            if pattern == &ending && refused(error)),
        "{result:#?}"
    );
    // Within the bound the value is computed, and the conditions are decided without a solver.
    let execution = execute_with_solver(
        &definition,
        subject(r#"f{}(shl{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("1048575")))"#),
        ExecutionOptions::default(),
        &undeciding,
    );
    assert!(
        matches!(
            execution.leaves.as_slice(),
            [ExecutionLeaf { pattern, halt_reason: HaltReason::Stuck, .. }]
                if pattern.term == internal_term(&definition, "pos{}()")
        ),
        "{execution:#?}"
    );
}

/// A search-pattern match is reported under the condition the simplifier and the solver left
/// undecided. Over an application whose result is above the size bound that report would rest on
/// the solver reading the hook as an arbitrary function (`<<Int` has no interpreted SMT
/// encoding: `1 <<Int 2^24 <=Int 0` would match), so the match is the unsupported-hook error
/// instead, with a solver and without one. A condition the solver proves or refutes is decided
/// (the match is reported without it, or there is none), a binding to the application decides
/// nothing and is reported, and within the bound the value is computed and the condition decided.
#[test]
fn a_search_match_is_not_reported_under_a_condition_on_a_result_above_the_size_bound() {
    let definition = size_bound_branching_definition();
    let undeciding = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let target = |condition: Option<&str>| Pattern {
        term: internal_term(&definition, "f{}(X:SortInt{})"),
        constraints: condition
            .into_iter()
            .map(|condition| {
                Predicate::Equals(
                    internal_term(&definition, condition),
                    internal_term(&definition, r#"\dv{SortBool{}}("true")"#),
                )
            })
            .collect(),
    };
    let subject = |amount: &str| Pattern {
        term: internal_term(
            &definition,
            &format!(r#"f{{}}(shl{{}}(\dv{{SortInt{{}}}}("1"), \dv{{SortInt{{}}}}("{amount}")))"#),
        ),
        constraints: Vec::new(),
    };
    let refused = |result: &Stoppable<Result<Vec<PatternMatch>, PatternMatchError>>| {
        matches!(
            result,
            Ok(Err(PatternMatchError::Simplification(
                SimplificationError::UnsupportedHook {
                    hook,
                    reason: UnsupportedHookReason::ResultTooLarge { .. },
                    ..
                }
            ))) if hook == "INT.shl"
        )
    };
    let matched = |result: &Stoppable<Result<Vec<PatternMatch>, PatternMatchError>>| match result {
        Ok(Ok(matches)) => Some(matches.len()),
        _ => None,
    };
    let nonpositive = r#"leInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#;
    let positive = r#"gtInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#;
    for condition in [nonpositive, positive] {
        let with_solver = match_disjunction_with_solver(
            &definition,
            &target(Some(condition)),
            &[subject("16777216")],
            SimplificationOptions::default(),
            &undeciding,
        );
        assert!(refused(&with_solver), "{condition}: {with_solver:#?}");
        let without_solver = match_disjunction(
            &definition,
            &target(Some(condition)),
            &[subject("16777216")],
        );
        assert!(refused(&without_solver), "{condition}: {without_solver:#?}");
    }
    // A condition the solver proves on every instance holds no decision about the value: the
    // match is reported, without it; one the solver refutes leaves no match.
    let proving = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Valid),
    };
    let refuting = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Refuted),
    };
    for (solver, expected) in [(&proving, 1), (&refuting, 0)] {
        let decided = match_disjunction_with_solver(
            &definition,
            &target(Some(positive)),
            &[subject("16777216")],
            SimplificationOptions::default(),
            solver,
        );
        assert_eq!(matched(&decided), Some(expected), "{decided:#?}");
        if let Ok(Ok(matches)) = &decided {
            assert!(
                matches.iter().all(|found| found.constraints.is_empty()),
                "{decided:#?}"
            );
        }
    }
    let bound = match_disjunction_with_solver(
        &definition,
        &target(None),
        &[subject("16777216")],
        SimplificationOptions::default(),
        &undeciding,
    );
    assert_eq!(matched(&bound), Some(1), "{bound:#?}");
    for (condition, expected) in [(nonpositive, 0), (positive, 1)] {
        let decided = match_disjunction_with_solver(
            &definition,
            &target(Some(condition)),
            &[subject("3")],
            SimplificationOptions::default(),
            &undeciding,
        );
        assert_eq!(
            matched(&decided),
            Some(expected),
            "{condition}: {decided:#?}"
        );
    }
}

/// `spin(X) = spin(s(X))` is a ground function equation that never reaches a value, calls no hook
/// and never reaches a term twice, so only the step deadline can end its simplification once the
/// iteration budget does not. `go` exposes `spin(a)` to the simplifier after one rewrite step.
fn tail_equation_loop_definition() -> BackendDefinition {
    spin_definition(
        r#"axiom{R} \implies{R}(
                \and{R}(\top{R}(), \and{R}(\in{SortT{}, R}(X0:SortT{}, Y:SortT{}), \top{R}())),
                \equals{SortInt{}, R}(spin{}(X0:SortT{}), \and{SortInt{}}(spin{}(s{}(Y:SortT{})), \top{SortInt{}}()))
            ) [label{}("spin-s")]"#,
    )
}

/// `spin(a) = spin(b)` and `spin(b) = spin(a)` rewrite `spin(a)` back to itself after two ground
/// steps, behind the same `go`.
fn swapping_equation_definition() -> BackendDefinition {
    spin_definition(
        r#"axiom{R} \implies{R}(
                \and{R}(\top{R}(), \and{R}(\in{SortT{}, R}(X0:SortT{}, a{}()), \top{R}())),
                \equals{SortInt{}, R}(spin{}(X0:SortT{}), \and{SortInt{}}(spin{}(b{}()), \top{SortInt{}}()))
            ) [label{}("spin-a")]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \and{R}(\in{SortT{}, R}(X0:SortT{}, b{}()), \top{R}())),
                \equals{SortInt{}, R}(spin{}(X0:SortT{}), \and{SortInt{}}(spin{}(a{}()), \top{SortInt{}}()))
            ) [label{}("spin-b")]"#,
    )
}

/// The `spin` signature and the rewrite `go`: `start(T) => kbox(spin(T))`, beside `equations`.
fn spin_definition(equations: &str) -> BackendDefinition {
    definition(&format!(
        r#"
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            sort SortT{{}} []
            symbol a{{}}() : SortT{{}} [constructor{{}}(), total{{}}()]
            symbol b{{}}() : SortT{{}} [constructor{{}}(), total{{}}()]
            symbol s{{}}(SortT{{}}) : SortT{{}} [constructor{{}}(), total{{}}()]
            symbol spin{{}}(SortT{{}}) : SortInt{{}} [function{{}}()]
            symbol start{{}}(SortT{{}}) : SortC{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol kbox{{}}(SortInt{{}}) : SortC{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            {equations}
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(start{{}}(T:SortT{{}}), \top{{SortC{{}}}}()),
                kbox{{}}(spin{{}}(T:SortT{{}}))
            ) [label{{}}("go")]
            "#
    ))
}

/// Execute the tail-loop fixture with the given iteration budget and a short step deadline.
/// The run happens on a worker thread so that a regression, an unbounded loop, fails the test
/// after a generous watchdog instead of hanging the suite.
fn execute_tail_equation_loop(
    max_simplification_iterations: usize,
    step_timeout: Duration,
    terminal_rules: BTreeSet<String>,
) -> ExecutionResult {
    execute_spin(
        false,
        max_simplification_iterations,
        step_timeout,
        terminal_rules,
    )
}

/// Execute `start(a)` over the growing loop or, with `cycle`, the swapping equations.
fn execute_spin(
    cycle: bool,
    max_simplification_iterations: usize,
    step_timeout: Duration,
    terminal_rules: BTreeSet<String>,
) -> ExecutionResult {
    let (sender, receiver) = std::sync::mpsc::channel();
    std::thread::Builder::new()
        .name("tail-equation-loop".into())
        .spawn(move || {
            let definition = if cycle {
                swapping_equation_definition()
            } else {
                tail_equation_loop_definition()
            };
            let a = Term::application(definition.symbols()["a"].clone(), Vec::new(), Vec::new());
            let initial = Pattern {
                term: Term::application(definition.symbols()["start"].clone(), Vec::new(), vec![a]),
                constraints: Vec::new(),
            };
            let result = execute(
                &definition,
                initial,
                ExecutionOptions {
                    max_simplification_iterations,
                    step_timeout: Some(step_timeout),
                    terminal_rules,
                    ..ExecutionOptions::default()
                },
            );
            let _ = sender.send(result);
        })
        .expect("execution thread should start");
    receiver
        .recv_timeout(Duration::from_secs(120))
        .expect("the step deadline should end the equation loop")
}

#[test]
fn step_deadline_interrupts_an_equation_loop_inside_a_step() {
    // The rewrite step `go` simplifies its successor `kbox(spin(a))`, which never reaches a
    // value. The deadline interrupts that simplification and the step reports its timeout on
    // the state it started from, as it does for a deadline observed between phases.
    let step_timeout = Duration::from_millis(50);

    let result = execute_tail_equation_loop(usize::MAX, step_timeout, BTreeSet::new());

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one execution leaf, found {:?}", result.leaves);
    };
    assert_eq!(
        leaf.halt_reason,
        HaltReason::Stopped(StopCause::Deadline(StepTimeoutMode::Manual(step_timeout)))
    );
    assert_eq!(leaf.depth, 0);
    assert!(
        matches!(
            leaf.pattern.term.kind(),
            TermKind::Application { symbol, .. } if symbol.name.as_ref() == "start"
        ),
        "expected the pre-step state start(a), found {:?}",
        leaf.pattern.term
    );
}

#[test]
fn step_deadline_ends_a_ground_equation_loop_at_the_default_budget() {
    // Each `spin` step is a determined ground function step, which the default budget does not
    // count; the caller's step deadline is what ends the loop.
    let step_timeout = Duration::from_millis(50);

    let result = execute_tail_equation_loop(
        DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
        step_timeout,
        BTreeSet::new(),
    );

    assert!(
        matches!(
            result.leaves.as_slice(),
            [ExecutionLeaf {
                halt_reason: HaltReason::Stopped(StopCause::Deadline(StepTimeoutMode::Manual(timeout))),
                ..
            }] if *timeout == step_timeout
        ),
        "leaves: {:?}",
        result.leaves
    );
}

#[test]
fn step_deadline_ends_an_equation_loop_after_a_terminal_rule() {
    // With `go` terminal the step also simplifies the successor; the interruption is still the
    // step's timeout, not a simplification failure.
    let step_timeout = Duration::from_millis(50);

    let result =
        execute_tail_equation_loop(usize::MAX, step_timeout, BTreeSet::from(["go".to_owned()]));

    assert!(
        matches!(
            result.leaves.as_slice(),
            [ExecutionLeaf {
                halt_reason: HaltReason::Stopped(StopCause::Deadline(StepTimeoutMode::Manual(timeout))),
                ..
            }] if *timeout == step_timeout
        ),
        "leaves: {:?}",
        result.leaves
    );
}

#[test]
fn a_successor_whose_evaluation_reaches_a_term_again_halts_with_the_cycle() {
    // `go` builds `kbox(spin(a))`, and the swapping equations rewrite `spin(a)` back to itself:
    // the successor has no normal form, so the step halts with the cycle long before the
    // deadline, naming the term reached again, and reports no state it would have reached.
    let result = execute_spin(true, usize::MAX, Duration::from_secs(60), BTreeSet::new());

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one execution leaf, found {:?}", result.leaves);
    };
    assert!(
        matches!(
            &leaf.halt_reason,
            HaltReason::Simplification(SimplificationError::EvaluationCycle { steps: 2, term })
                if matches!(term.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == "spin")
        ),
        "{leaf:?}"
    );
}

#[test]
fn execution_stops_before_work_when_the_request_is_cancelled() {
    let definition = definition("");
    let initial = subject(&definition, "zero");
    let token = CancellationToken::new();
    token.cancel();

    let result = token.scope(|| execute(&definition, initial.clone(), ExecutionOptions::default()));

    assert_eq!(
        result.leaves,
        [ExecutionLeaf {
            stops: 0,
            arrivals: 0,
            pattern: initial,
            depth: 0,
            trace: Vec::new(),
            branch: Vec::new(),
            observations: Vec::new(),
            effects: Vec::new(),
            io: k_rust_backend::transition::ExecutionIoState::default(),
            halt_reason: HaltReason::Stopped(StopCause::Cancelled),
            diagnostics: Vec::new(),
        }]
    );
}

#[test]
fn stops_exactly_at_the_requested_depth_bound() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                wrap{}(X:SortS{})
            ) [label{}("loop")]
            "#,
    );

    let result = execute(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions {
            max_depth: 3,
            ..ExecutionOptions::default()
        },
    );
    assert_eq!(result.leaves.len(), 1);
    assert_eq!(result.leaves[0].depth, 3);
    assert_eq!(result.leaves[0].trace.len(), 3);
    assert_eq!(
        result.leaves[0].halt_reason,
        HaltReason::DepthBound { open: None }
    );
}

#[test]
fn stuck_branch_and_depth_bounded_branch_are_both_results() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("start")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("loop"))
            ) [label{}("start-loop")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("start")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("done"))
            ) [label{}("start-done")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("loop")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("loop"))
            ) [label{}("loop")]
            "#,
    );

    let result = execute(
        &definition,
        subject(&definition, "start"),
        ExecutionOptions {
            max_depth: 2,
            ..ExecutionOptions::default()
        },
    );

    // `start -> loop -> loop` reaches the bound while `start -> done` halts; a depth-bounded
    // result covers both paths, so each contributes its own leaf.
    assert_eq!(result.leaves.len(), 2, "{:?}", result.leaves);
    let done = result
        .leaves
        .iter()
        .find(|leaf| leaf.pattern == subject(&definition, "done"))
        .expect("the halted branch is a result");
    assert_eq!(done.depth, 1);
    assert_eq!(done.halt_reason, HaltReason::Stuck);
    let looping = result
        .leaves
        .iter()
        .find(|leaf| leaf.pattern == subject(&definition, "loop"))
        .expect("the branch stopped at the bound is a result");
    assert_eq!(looping.depth, 2);
    assert_eq!(looping.halt_reason, HaltReason::DepthBound { open: None });
}

fn stop_rule_definition() -> BackendDefinition {
    definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(\dv{SortS{}}("start")),
                    \top{SortC{}}()
                ),
                wrap{}(\dv{SortS{}}("middle"))
            ) [label{}("first")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(\dv{SortS{}}("middle")),
                    \top{SortC{}}()
                ),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("stop")]
            "#,
    )
}

#[test]
fn stops_before_applying_a_cut_point_rule() {
    let definition = stop_rule_definition();
    let result = execute(
        &definition,
        subject(&definition, "start"),
        ExecutionOptions {
            cut_point_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one cut-point leaf, found {:?}", result.leaves);
    };
    assert_eq!(leaf.depth, 1);
    assert_eq!(leaf.pattern, subject(&definition, "middle"));
    assert_eq!(leaf.trace.len(), 1);
    let HaltReason::CutPointRule {
        rule, next_states, ..
    } = &leaf.halt_reason
    else {
        panic!("expected a cut-point halt, found {:?}", leaf.halt_reason);
    };
    assert_eq!(rule, "stop");
    assert_eq!(next_states.len(), 1);
    assert_eq!(
        next_states[0].pattern.term,
        internal_term(&definition, r#"done{}(\dv{SortS{}}("done"))"#)
    );
}

#[test]
fn stops_after_applying_a_terminal_rule() {
    let definition = stop_rule_definition();
    let result = execute(
        &definition,
        subject(&definition, "start"),
        ExecutionOptions {
            terminal_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one terminal leaf, found {:?}", result.leaves);
    };
    assert_eq!(leaf.depth, 2);
    assert_eq!(
        leaf.pattern.term,
        internal_term(&definition, r#"done{}(\dv{SortS{}}("done"))"#)
    );
    assert_eq!(leaf.trace.len(), 2);
    assert_eq!(
        leaf.halt_reason,
        HaltReason::TerminalRule {
            rule: "stop".into(),
            open: None
        }
    );
}

fn unconditional_branch_definition() -> BackendDefinition {
    definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("left"))
            ) [label{}("left")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("right"))
            ) [label{}("right")]
            "#,
    )
}

fn converging_execution_definition() -> BackendDefinition {
    definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("initial")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("left"))
            ) [label{}("initial-left")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("initial")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("right"))
            ) [label{}("initial-right")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("left")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("merged"))
            ) [label{}("left-merged")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("right")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("merged"))
            ) [label{}("right-merged")]
            "#,
    )
}

#[test]
fn converging_branches_yield_one_final_leaf() {
    let definition = converging_execution_definition();
    let result = execute(
        &definition,
        subject(&definition, "initial"),
        ExecutionOptions::default(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!(
            "expected one merged final configuration: {:?}",
            result.leaves
        );
    };
    assert_eq!(leaf.pattern, subject(&definition, "merged"));
    assert_eq!(leaf.depth, 2);
    assert_eq!(leaf.halt_reason, HaltReason::Stuck);
    assert_eq!(
        leaf.trace
            .iter()
            .map(|entry| entry.label.as_deref().unwrap())
            .collect::<Vec<_>>(),
        ["initial-left", "left-merged"]
    );
}

fn transition_labels(leaf: &ExecutionLeaf) -> Vec<&str> {
    leaf.observations
        .iter()
        .filter_map(|event| match event {
            ObservationEvent::Transition(observation) => observation.rule_label.as_deref(),
            ObservationEvent::Uncommitted(_) | ObservationEvent::Evaluation(_) => None,
        })
        .collect()
}

#[test]
fn path_set_keeps_each_converging_path_with_its_own_observations() {
    let definition = converging_execution_definition();
    let run = |result_modality| {
        execute_observed(
            &definition,
            subject(&definition, "initial"),
            ExecutionOptions {
                result_modality,
                ..ExecutionOptions::default()
            },
            &ObservationOptions::all(),
        )
    };

    let state_set = run(ResultModality::StateSet);
    assert_eq!(state_set.modality, ResultModality::StateSet);
    let [merged] = state_set.leaves.as_slice() else {
        panic!("expected one merged configuration: {:?}", state_set.leaves);
    };
    assert_eq!(transition_labels(merged), ["initial-left", "left-merged"]);

    let path_set = run(ResultModality::PathSet);
    assert_eq!(path_set.modality, ResultModality::PathSet);
    let [left, right] = path_set.leaves.as_slice() else {
        panic!("expected one leaf per path: {:?}", path_set.leaves);
    };
    for leaf in [left, right] {
        assert_eq!(leaf.pattern, subject(&definition, "merged"));
        assert_eq!(leaf.depth, 2);
        assert_eq!(leaf.halt_reason, HaltReason::Stuck);
        assert_eq!(leaf.branch.len(), 2);
    }
    assert_ne!(left.branch, right.branch);
    assert_eq!(transition_labels(left), ["initial-left", "left-merged"]);
    assert_eq!(transition_labels(right), ["initial-right", "right-merged"]);
    // The state-set leaf is the first path's leaf, unchanged.
    assert_eq!(merged, left);
    assert_eq!(path_set.discarded, state_set.discarded);
}

/// `d` is reached at the depth bound through `b` (`a -> b -> d`) and stuck directly (`a -> d`). A
/// depth-bound leaf says only that `d`'s subtree was not explored, so it does not stand for the
/// stuck leaf, which says the subtree is `d` alone: when the bound leaf comes first both are kept.
/// A stuck leaf says everything about `d`'s subtree, so when it comes first it absorbs the bound
/// leaf. Depth-first order follows rule declaration order. An absorbed leaf's diagnostics stay
/// with the stuck leaf that absorbs it: `c` is stuck at depth 1 (`to-c`) and reached at the depth
/// bound 2 through `b`, whose rule builds `norm(a)`, which `norm-c` evaluates to `c` on a condition
/// whose simplification exhausts the budget; the state-set leaf is the stuck one, with the bound
/// leaf's diagnostics.
#[test]
fn a_stuck_leaf_absorbs_a_later_bound_leaf_of_its_configuration_but_not_the_reverse() {
    let rule = |label: &str, from: &str, to: &str| {
        format!(
            r#"
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(wrap{{}}(\dv{{SortS{{}}}}("{from}")), \top{{SortC{{}}}}()),
                wrap{{}}(\dv{{SortS{{}}}}("{to}"))
            ) [label{{}}("{label}")]"#
        )
    };
    let through_b = [rule("a-b", "a", "b"), rule("b-d", "b", "d")].concat();
    let direct = rule("a-d", "a", "d");
    for (rules, expected) in [
        (
            [through_b.as_str(), direct.as_str()].concat(),
            vec![
                (2, HaltReason::DepthBound { open: None }),
                (1, HaltReason::Stuck),
            ],
        ),
        (
            [direct.as_str(), through_b.as_str()].concat(),
            vec![(1, HaltReason::Stuck)],
        ),
    ] {
        let definition = definition(&rules);
        let result = execute(
            &definition,
            subject(&definition, "a"),
            ExecutionOptions {
                max_depth: 2,
                ..ExecutionOptions::default()
            },
        );
        assert!(
            result
                .leaves
                .iter()
                .all(|leaf| leaf.pattern == subject(&definition, "d")),
            "{result:#?}"
        );
        assert_eq!(
            result
                .leaves
                .iter()
                .map(|leaf| (leaf.depth, leaf.halt_reason.clone()))
                .collect::<Vec<_>>(),
            expected
        );
    }

    let definition = search_definition(
        &[
            crate::support::rule("to-c", "start{}()", "c{}()"),
            crate::support::rule("to-b", "start{}()", "b{}()"),
            crate::support::rule("b-norm", "b{}()", "norm{}(a{}())"),
        ]
        .concat(),
    );
    let start = Pattern {
        term: internal_term(&definition, "start{}()"),
        constraints: Vec::new(),
    };
    let c = internal_term(&definition, "c{}()");
    let condition = condition_exhausted(&definition, "norm-c", 3);
    let run = |result_modality| {
        execute(
            &definition,
            start.clone(),
            ExecutionOptions {
                max_depth: 2,
                max_simplification_iterations: 3,
                result_modality,
                ..ExecutionOptions::default()
            },
        )
    };
    let read = |leaf: &ExecutionLeaf| {
        assert_eq!(leaf.pattern.term, c, "{leaf:#?}");
        (
            leaf.depth,
            leaf.halt_reason.clone(),
            leaf.diagnostics.clone(),
        )
    };
    // Each path ends at `c`, a stuck leaf at depth 1 and a depth-bound one at 2, and each end
    // asks the count its path owes (T400-END): the steps wrote applications of `functional{}()`
    // constructors, so each records the pair, t400's `one-value` and t397's `functional-axiom`,
    // first, beside the `norm` path's exhausted condition; the absorbing leaf holds each once.
    let counted = |diagnostics: &[BackendDiagnostic]| {
        [
            BackendDiagnostic::ParameterReading(crate::support::ONE_VALUE),
            BackendDiagnostic::ParameterReading(crate::support::FUNCTIONAL_AXIOM),
        ]
        .into_iter()
        .chain(diagnostics.iter().cloned())
        .collect::<Vec<_>>()
    };
    let path_set = run(ResultModality::PathSet);
    assert_eq!(
        path_set.leaves.iter().map(read).collect::<Vec<_>>(),
        [
            (1, HaltReason::Stuck, counted(&[])),
            (
                2,
                HaltReason::DepthBound { open: None },
                counted(&condition)
            ),
        ]
    );
    let state_set = run(ResultModality::StateSet);
    assert_eq!(
        state_set.leaves.iter().map(read).collect::<Vec<_>>(),
        [(1, HaltReason::Stuck, counted(&condition))]
    );
}

/// Two paths end in the one configuration `c`: `start => c` (`to-c`), and `start => norm(a)`
/// (`to-norm`), which `norm-c` evaluates to `c` on a condition whose simplification exhausts the
/// budget, so only that path reports the exhaustion. Whichever path the state-set leaf keeps as
/// its witness (the first in rule declaration order), it carries the diagnostics of both paths,
/// so the state-set result is diagnostic-free exactly when the path-set result is. The path-set
/// result keeps one leaf per path with that path's own diagnostics.
#[test]
fn a_state_set_leaf_keeps_the_diagnostics_of_every_merged_path() {
    for rules in [["to-c", "to-norm"], ["to-norm", "to-c"]] {
        let definition = search_definition(
            &rules
                .map(|label| match label {
                    "to-c" => rule("to-c", "start{}()", "c{}()"),
                    _ => rule("to-norm", "start{}()", "norm{}(a{}())"),
                })
                .concat(),
        );
        let start = Pattern {
            term: internal_term(&definition, "start{}()"),
            constraints: Vec::new(),
        };
        let c = internal_term(&definition, "c{}()");
        // Both steps write a constructor (`c`, and `a` under `norm`, whose successor `c` the
        // step introduced), each `functional{}()`, so every path's end at `c` asks the count it
        // owes (T400-END: a stuck leaf is an end) and records the pair, t400's `one-value` and
        // t397's `functional-axiom`, first; the merged leaf holds each once.
        let counted = |diagnostics: &[BackendDiagnostic]| {
            [
                BackendDiagnostic::ParameterReading(crate::support::ONE_VALUE),
                BackendDiagnostic::ParameterReading(crate::support::FUNCTIONAL_AXIOM),
            ]
            .into_iter()
            .chain(diagnostics.iter().cloned())
            .collect::<Vec<_>>()
        };
        let condition = counted(&condition_exhausted(&definition, "norm-c", 3));
        let run = |result_modality| {
            execute(
                &definition,
                start.clone(),
                ExecutionOptions {
                    max_simplification_iterations: 3,
                    result_modality,
                    ..ExecutionOptions::default()
                },
            )
        };
        let last_rewrite = |leaf: &ExecutionLeaf| {
            leaf.trace
                .iter()
                .rev()
                .find(|entry| entry.kind == TraceKind::Rewrite)
                .map(|entry| entry.unique_id.clone())
                .expect("the path took a rewrite rule")
        };

        let state_set = run(ResultModality::StateSet);
        let [leaf] = state_set.leaves.as_slice() else {
            panic!(
                "{rules:?}: expected one state-set leaf: {:?}",
                state_set.leaves
            );
        };
        assert_eq!(leaf.pattern.term, c, "{rules:?}");
        assert_eq!(leaf.halt_reason, HaltReason::Stuck, "{rules:?}");
        assert_eq!(last_rewrite(leaf), rules[0], "{rules:?}");
        assert_eq!(leaf.diagnostics, condition, "{rules:?}");

        let path_set = run(ResultModality::PathSet);
        let mut paths = path_set
            .leaves
            .iter()
            .map(|leaf| {
                assert_eq!(leaf.pattern.term, c, "{rules:?}");
                assert_eq!(leaf.halt_reason, HaltReason::Stuck, "{rules:?}");
                (last_rewrite(leaf), leaf.diagnostics.clone())
            })
            .collect::<Vec<_>>();
        paths.sort_by(|left, right| left.0.cmp(&right.0));
        assert_eq!(
            paths,
            [
                ("to-c".to_owned(), counted(&[])),
                ("to-norm".to_owned(), condition.clone()),
            ],
            "{rules:?}"
        );
    }
}

/// A terminal-rule leaf records the rule by which its path arrived, not a property of its
/// configuration: `c` reached by `a-to-c` (terminal) ends there, but `c` reached through `b` and
/// `e` goes on to `d`. So under `StateSet` a later depth-bound leaf of `c` is not absorbed by the
/// terminal leaf of `c`; absorbing it would make the bounded result `{c}` read as complete,
/// while the complete result also holds `d`.
#[test]
fn a_terminal_leaf_does_not_absorb_a_bound_leaf() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortT{} []
                symbol a{}() : SortT{} [constructor{}()]
                symbol b{}() : SortT{} [constructor{}()]
                symbol c{}() : SortT{} [constructor{}()]
                symbol d{}() : SortT{} [constructor{}()]
                symbol e{}() : SortT{} [constructor{}()]
                axiom{} \rewrites{SortT{}}(\and{SortT{}}(a{}(), \top{SortT{}}()), c{}())
                    [label{}("a-to-c")]
                axiom{} \rewrites{SortT{}}(\and{SortT{}}(b{}(), \top{SortT{}}()), e{}())
                    [label{}("b-to-e")]
                axiom{} \rewrites{SortT{}}(\and{SortT{}}(e{}(), \top{SortT{}}()), c{}())
                    [label{}("e-to-c")]
                axiom{} \rewrites{SortT{}}(\and{SortT{}}(c{}(), \top{SortT{}}()), d{}())
                    [label{}("c-to-d")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let constant = |name: &str| Pattern {
        term: internal_term(&definition, &format!("{name}{{}}()")),
        constraints: Vec::new(),
    };
    let run = |max_depth, result_modality| {
        execute_disjunction_with_solver_and_observer(
            &definition,
            vec![constant("a"), constant("b")],
            ExecutionOptions {
                max_depth,
                result_modality,
                terminal_rules: BTreeSet::from(["a-to-c".to_owned()]),
                ..ExecutionOptions::default()
            },
            &NoSolver,
            |_| {},
        )
        .leaves
        .into_iter()
        .map(|leaf| {
            let TermKind::Application { symbol, .. } = leaf.pattern.term.kind() else {
                panic!("expected a constant: {:?}", leaf.pattern);
            };
            (symbol.name.to_string(), leaf.depth, leaf.halt_reason)
        })
        .collect::<Vec<_>>()
    };
    let terminal = || HaltReason::TerminalRule {
        rule: "a-to-c".to_owned(),
        open: None,
    };

    for modality in [ResultModality::PathSet, ResultModality::StateSet] {
        assert_eq!(
            run(2, modality),
            [
                ("c".to_owned(), 1, terminal()),
                ("c".to_owned(), 2, HaltReason::DepthBound { open: None })
            ],
            "{modality:?}"
        );
    }
    assert_eq!(
        run(100, ResultModality::StateSet),
        [
            ("c".to_owned(), 1, terminal()),
            ("d".to_owned(), 3, HaltReason::Stuck)
        ]
    );
}

/// A terminal-rule leaf says its configuration is final; a cut-point, branch or depth-bound leaf
/// of the same configuration says it goes on or was not explored. Neither means the other, so a
/// state-set result keeps both, as the path-set result does, whichever comes first: `c` reached
/// by the terminal rule is a final configuration, and `c` reached otherwise has the successor `d`.
#[test]
fn a_terminal_leaf_is_absorbed_only_by_a_leaf_final_in_its_own_right() {
    let definition = |rules: &[(&str, &str, &str)]| {
        let mut source = String::from("[]\nmodule MAIN\n sort SortT{} []\n");
        for name in ["a", "b", "c", "d", "d1", "d2", "e"] {
            source.push_str(&format!(
                " symbol {name}{{}}() : SortT{{}} [constructor{{}}()]\n"
            ));
        }
        for (label, from, to) in rules {
            source.push_str(&format!(
                " axiom{{}} \\rewrites{{SortT{{}}}}(\\and{{SortT{{}}}}({from}{{}}(), \\top{{SortT{{}}}}()), {to}{{}}()) [label{{}}(\"{label}\")]\n"
            ));
        }
        source.push_str("endmodule []\n");
        BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap()
    };
    let run = |definition: &BackendDefinition, initial: &[&str], options: ExecutionOptions| {
        let initial = initial
            .iter()
            .map(|name| Pattern {
                term: internal_term(definition, &format!("{name}{{}}()")),
                constraints: Vec::new(),
            })
            .collect();
        let mut leaves = execute_disjunction_with_solver_and_observer(
            definition,
            initial,
            options,
            &NoSolver,
            |_| {},
        )
        .leaves
        .into_iter()
        .map(|leaf| {
            let TermKind::Application { symbol, .. } = leaf.pattern.term.kind() else {
                panic!("expected a constant: {:?}", leaf.pattern);
            };
            let halt = match &leaf.halt_reason {
                HaltReason::Branch { branches, .. } => format!("Branch({})", branches.len()),
                HaltReason::CutPointRule { rule, .. } => format!("CutPointRule({rule})"),
                other => format!("{other:?}"),
            };
            (symbol.name.to_string(), leaf.depth, halt)
        })
        .collect::<Vec<_>>();
        leaves.sort();
        leaves
    };
    let both = |options: &dyn Fn(ResultModality) -> ExecutionOptions,
                definition: &BackendDefinition,
                initial: &[&str],
                context: &str| {
        let path_set = run(definition, initial, options(ResultModality::PathSet));
        let state_set = run(definition, initial, options(ResultModality::StateSet));
        assert_eq!(path_set.len(), 2, "{context}: {path_set:?}");
        assert_eq!(state_set, path_set, "{context}");
    };

    // One initial state `e` branching into `a` and `b`, both reaching `c`, which a cut-point rule
    // leaves; one of `a-to-c` and `b-to-c` is terminal.
    let cut_point = definition(&[
        ("e-to-a", "e", "a"),
        ("e-to-b", "e", "b"),
        ("a-to-c", "a", "c"),
        ("b-to-c", "b", "c"),
        ("c-to-d", "c", "d"),
    ]);
    for terminal in ["a-to-c", "b-to-c"] {
        both(
            &|result_modality| ExecutionOptions {
                result_modality,
                terminal_rules: BTreeSet::from([terminal.to_owned()]),
                cut_point_rules: BTreeSet::from(["c-to-d".to_owned()]),
                ..ExecutionOptions::default()
            },
            &cut_point,
            &["e"],
            &format!("cut point, terminal {terminal}"),
        );
    }

    // `c` branches into `d1` and `d2`, which a run stopping at branches reports as a branch leaf.
    let branching = definition(&[
        ("a-to-c", "a", "c"),
        ("b-to-c", "b", "c"),
        ("c-to-d1", "c", "d1"),
        ("c-to-d2", "c", "d2"),
    ]);
    // `c` is left at the depth bound.
    let bounded = definition(&[
        ("a-to-c", "a", "c"),
        ("b-to-c", "b", "c"),
        ("c-to-d", "c", "d"),
    ]);
    for initial in [["a", "b"], ["b", "a"]] {
        both(
            &|result_modality| ExecutionOptions {
                result_modality,
                branch_mode: ExecutionBranchMode::StopAtBranch,
                terminal_rules: BTreeSet::from(["b-to-c".to_owned()]),
                ..ExecutionOptions::default()
            },
            &branching,
            &initial,
            &format!("branch, initial {initial:?}"),
        );
        both(
            &|result_modality| ExecutionOptions {
                result_modality,
                max_depth: 1,
                terminal_rules: BTreeSet::from(["b-to-c".to_owned()]),
                ..ExecutionOptions::default()
            },
            &bounded,
            &initial,
            &format!("depth bound, initial {initial:?}"),
        );
    }
}

#[test]
fn bottom_leaves_are_not_merged() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("a")), \top{SortC{}}()),
                \bottom{SortC{}}()
            ) [label{}("bottom")]
            "#,
    );
    let initial = subject(&definition, "a");
    let result = execute_disjunction_with_solver_and_observer(
        &definition,
        vec![initial.clone(), initial],
        ExecutionOptions::default(),
        &NoSolver,
        |_| {},
    );

    assert_eq!(result.leaves.len(), 2);
    assert!(
        result
            .leaves
            .iter()
            .all(|leaf| matches!(leaf.halt_reason, HaltReason::Trivial { .. }))
    );
}

#[test]
fn breadth_bound_frontier_is_merged() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("a")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("merged"))
            ) [label{}("first")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("a")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("merged"))
            ) [label{}("second")]
            "#,
    );
    let result = execute(
        &definition,
        subject(&definition, "a"),
        ExecutionOptions {
            max_breadth: Some(1),
            ..ExecutionOptions::default()
        },
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one merged breadth frontier: {:?}", result.leaves);
    };
    assert_eq!(leaf.pattern, subject(&definition, "merged"));
    assert_eq!(leaf.halt_reason, HaltReason::BreadthBound);
}

#[test]
fn observation_filter_installation_is_atomic() {
    let definition = unconditional_branch_definition();

    assert_eq!(
        ObservationOptions::with_rules(&definition, ["left", "missing"]),
        Err(ObservationFilterError::UnknownRule("missing".into()))
    );
    assert!(ObservationOptions::with_rules(&definition, ["left", "right"]).is_ok());
    assert_eq!(
        ObservationOptions::with_rules(&definition, ["left", "left"]),
        Err(ObservationFilterError::DuplicateRule("left".into()))
    );
    assert_eq!(
        ObservationOptions::with_rules(&definition, ["builtin:IO.logString"]),
        Err(ObservationFilterError::UnknownRule(
            "builtin:IO.logString".into()
        ))
    );
}

#[test]
fn observation_filter_rejects_identity_shared_across_theories() {
    let definition = definition(
        r#"
            symbol value{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \top{R}()),
                \equals{SortS{}, R}(
                    value{}(),
                    \and{SortS{}}(\dv{SortS{}}("one"), \top{SortS{}}())
                )
            ) [label{}("shared")]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    value{}(),
                    \and{SortS{}}(\dv{SortS{}}("two"), \top{SortS{}}())
                )
            ) [label{}("shared"), simplification{}()]
            "#,
    );
    assert_eq!(
        ObservationOptions::with_rules(&definition, ["shared"]),
        Err(ObservationFilterError::AmbiguousRule("shared".into()))
    );
}

/// The rules a function equation's disjunctive argument binder is internalized as are the
/// alternatives of one axiom: its identity selects them all, at the root of the binder and below
/// a symbol of it alike.
#[test]
fn observation_filter_selects_every_alternative_of_a_function_equation() {
    let definition = definition(
        r#"
            sort SortB{} []
            symbol box{}(SortS{}) : SortB{} [constructor{}(), functional{}()]
            symbol pick{}(SortS{}) : SortS{} [function{}()]
            symbol inner{}(SortB{}) : SortS{} [function{}()]
            axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(
                        \in{SortS{}, R}(
                            X:SortS{},
                            \or{SortS{}}(\dv{SortS{}}("one"), \dv{SortS{}}("two"))
                        ),
                        \top{R}()
                    )
                ),
                \equals{SortS{}, R}(
                    pick{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("picked"), \top{SortS{}}())
                )
            ) [label{}("pick-either")]
            axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(
                        \in{SortB{}, R}(
                            X:SortB{},
                            box{}(\or{SortS{}}(\dv{SortS{}}("one"), \dv{SortS{}}("two")))
                        ),
                        \top{R}()
                    )
                ),
                \equals{SortS{}, R}(
                    inner{}(X:SortB{}),
                    \and{SortS{}}(\dv{SortS{}}("picked"), \top{SortS{}}())
                )
            ) [label{}("inner-either")]
            "#,
    );
    for identity in ["pick-either", "inner-either"] {
        let alternatives = definition
            .function_theory()
            .values()
            .flat_map(BTreeMap::values)
            .flatten()
            .filter(|rule| rule.attributes.unique_id == identity)
            .map(|rule| rule.lhs_alternative)
            .collect::<BTreeSet<_>>();
        assert_eq!(
            alternatives,
            BTreeSet::from([Some(0), Some(1)]),
            "{identity}"
        );
        assert!(
            ObservationOptions::with_rules(&definition, [identity]).is_ok(),
            "{identity}"
        );
    }
}

#[test]
fn observation_filter_accepts_definedness_identity() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{R, R}(
                    \ceil{SortS{}, R}(link{}(X:SortS{})),
                    \top{R}()
                )
            ) [label{}("defined-link")]
            "#,
    );
    assert!(ObservationOptions::with_rules(&definition, ["defined-link"]).is_ok());
}

/// A leaf's observation stream without payloads.
#[derive(Debug, PartialEq)]
enum Observed<'a> {
    Transition(&'a str, TransitionClass),
    Evaluation(&'a str, EvaluationClass, usize),
}

fn observed(leaf: &ExecutionLeaf) -> Vec<Observed<'_>> {
    observed_stream(&leaf.observations)
}

fn observed_stream(observations: &[ObservationEvent]) -> Vec<Observed<'_>> {
    observations
        .iter()
        .map(|event| match event {
            ObservationEvent::Transition(observation) => {
                Observed::Transition(observation.id.rule.as_str(), observation.class)
            }
            ObservationEvent::Evaluation(observation) => Observed::Evaluation(
                observation.rule.as_str(),
                observation.class,
                observation.anchor,
            ),
            ObservationEvent::Uncommitted(_) => panic!("rollback leaked into a leaf"),
        })
        .collect()
}

/// Under unfiltered observation, the transition events are exactly `branch` in order, and every
/// evaluation is anchored after the transitions that precede it in the stream.
fn assert_observations_anchor_into_branch(leaf: &ExecutionLeaf) {
    assert_stream_anchors_into_branch(&leaf.branch, &leaf.observations);
}

fn assert_stream_anchors_into_branch(
    branch: &[k_rust_backend::transition::TransitionId],
    observations: &[ObservationEvent],
) {
    let mut transitions = Vec::new();
    for event in observations {
        match event {
            ObservationEvent::Transition(observation) => transitions.push(observation.id.clone()),
            ObservationEvent::Evaluation(observation) => {
                assert_eq!(observation.anchor, transitions.len(), "{observation:?}");
            }
            ObservationEvent::Uncommitted(_) => panic!("rollback leaked into a leaf"),
        }
    }
    assert_eq!(transitions, branch);
}

/// `value()` evaluates by a function equation; `left` and `right` both apply to any `wrap`, and
/// only `left`'s successor calls `value()`.
fn evaluating_branch_definition() -> BackendDefinition {
    definition(
        r#"
            symbol value{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \top{R}()),
                \equals{SortS{}, R}(
                    value{}(),
                    \and{SortS{}}(\dv{SortS{}}("value"), \top{SortS{}}())
                )
            ) [label{}("value")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(value{}())
            ) [label{}("left")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("right"))
            ) [label{}("right")]
            "#,
    )
}

#[test]
fn successor_function_equation_is_an_evaluation_anchored_after_its_rewrite() {
    let definition = definition(
        r#"
            symbol value{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \top{R}()),
                \equals{SortS{}, R}(
                    value{}(),
                    \and{SortS{}}(\dv{SortS{}}("value"), \top{SortS{}}())
                )
            ) [label{}("value")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(value{}())
            ) [label{}("step")]
            "#,
    );
    let result = execute_observed(
        &definition,
        subject(&definition, "start"),
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one execution leaf: {:?}", result.leaves);
    };
    assert_eq!(
        observed(leaf),
        [
            Observed::Transition("step", TransitionClass::Rewrite),
            Observed::Evaluation("value", EvaluationClass::FunctionEquation, 1),
        ]
    );
    assert_observations_anchor_into_branch(leaf);
    let ObservationEvent::Evaluation(evaluation) = &leaf.observations[1] else {
        unreachable!("checked above");
    };
    assert_eq!(evaluation.rule_label.as_deref(), Some("value"));
    assert_eq!(evaluation.after, leaf.pattern);
}

#[test]
fn sibling_branches_anchor_their_evaluations_into_their_own_branch() {
    let definition = evaluating_branch_definition();
    let initial = Pattern {
        term: internal_term(&definition, r#"wrap{}(value{}())"#),
        constraints: Vec::new(),
    };
    let result = execute_observed(
        &definition,
        initial.clone(),
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );

    let streams = result
        .leaves
        .iter()
        .inspect(|leaf| assert_observations_anchor_into_branch(leaf))
        .map(observed)
        .collect::<Vec<_>>();
    assert_eq!(streams.len(), 2, "{streams:?}");
    for expected in [
        vec![
            Observed::Evaluation("value", EvaluationClass::FunctionEquation, 0),
            Observed::Transition("left", TransitionClass::Rewrite),
            Observed::Evaluation("value", EvaluationClass::FunctionEquation, 1),
        ],
        vec![
            Observed::Evaluation("value", EvaluationClass::FunctionEquation, 0),
            Observed::Transition("right", TransitionClass::Rewrite),
        ],
    ] {
        assert!(streams.contains(&expected), "{streams:?}");
    }

    let mut unobserved = result.clone();
    for leaf in &mut unobserved.leaves {
        leaf.branch.clear();
        leaf.observations.clear();
    }
    assert_eq!(
        unobserved,
        execute(&definition, initial, ExecutionOptions::default())
    );
}

/// `value()` evaluates by a function equation; `step` rewrites any `wrap` to a `wrap` whose
/// argument calls `value()`, so every successor is normalized by one evaluation.
fn evaluating_loop_definition() -> BackendDefinition {
    definition(
        r#"
            symbol value{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \top{R}()),
                \equals{SortS{}, R}(
                    value{}(),
                    \and{SortS{}}(\dv{SortS{}}("value"), \top{SortS{}}())
                )
            ) [label{}("value")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                wrap{}(value{}())
            ) [label{}("step")]
            "#,
    )
}

/// A cut-point rule is proposed, not committed: the leaf stays at the state before it, so its
/// branch holds only the transitions that produced that state and no evaluation of the proposed
/// successor is anchored past it.
#[test]
fn cut_point_leaf_observes_only_the_transitions_that_produced_its_state() {
    let definition = definition(
        r#"
            symbol value{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \top{R}()),
                \equals{SortS{}, R}(
                    value{}(),
                    \and{SortS{}}(\dv{SortS{}}("value"), \top{SortS{}}())
                )
            ) [label{}("value")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("start")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("middle"))
            ) [label{}("first")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("middle")), \top{SortC{}}()),
                done{}(value{}())
            ) [label{}("stop")]
            "#,
    );
    let options = ExecutionOptions {
        cut_point_rules: BTreeSet::from(["stop".into()]),
        ..ExecutionOptions::default()
    };
    let result = execute_observed(
        &definition,
        subject(&definition, "start"),
        options.clone(),
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one cut-point leaf: {:?}", result.leaves);
    };
    let HaltReason::CutPointRule { next_states, .. } = &leaf.halt_reason else {
        panic!("expected a cut-point leaf: {:?}", leaf.halt_reason);
    };
    assert_eq!(leaf.pattern, subject(&definition, "middle"));
    assert_eq!(leaf.depth, 1);
    assert_eq!(
        observed(leaf),
        [Observed::Transition("first", TransitionClass::Rewrite)]
    );
    assert_observations_anchor_into_branch(leaf);
    let [next] = next_states.as_slice() else {
        panic!("expected one proposed successor");
    };
    assert_eq!(next.unique_id, "stop");
    // The proposed successor carries the events it would add after the leaf's branch.
    assert_eq!(
        observed_stream(&next.observations),
        [
            Observed::Transition("stop", TransitionClass::Rewrite),
            Observed::Evaluation("value", EvaluationClass::FunctionEquation, 2),
        ]
    );

    assert_eq!(
        without_observations(result),
        execute(&definition, subject(&definition, "start"), options)
    );
}

/// A cut-point successor that normalizes to bottom (`dead` is declared total, and its equation
/// reduces it to bottom) is an undefined step of the state it was proposed from: the path ends
/// in a `Trivial` leaf over that state, on its branch, which the step's transition is not on;
/// the transition is rolled back.
#[test]
fn a_bottom_cut_point_successor_leaf_observes_the_rule_that_produced_it() {
    let definition = definition(
        r#"
            symbol dead{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    dead{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("dead"), \bottom{SortS{}}())
                )
            ) [label{}("dead"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(dead{}(\dv{SortS{}}("left")))
            ) [label{}("stop")]
            "#,
    );
    let result = execute_observed(
        &definition,
        subject(&definition, "start"),
        ExecutionOptions {
            cut_point_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one leaf: {:?}", result.leaves);
    };
    assert!(
        matches!(leaf.halt_reason, HaltReason::Trivial { .. }),
        "{:?}",
        leaf.halt_reason
    );
    assert_observations_anchor_into_branch(leaf);
    assert_eq!(leaf.depth, 0, "{leaf:?}");
    assert_eq!(leaf.pattern, subject(&definition, "start"));
    assert_eq!(observed(leaf), []);
    let [discarded] = result.discarded.as_slice() else {
        panic!("expected one discarded transition: {:?}", result.discarded);
    };
    assert_eq!(discarded.rule_label.as_deref(), Some("stop"));
    assert_eq!(discarded.reason, UncommittedReason::RolledBack);
}

/// A cut-point candidate owns the work done for it: the diagnostics and the evaluations of its
/// normalization land on the same candidate, and the parent leaf carries neither.
#[test]
fn a_cut_point_candidate_owns_both_the_diagnostics_and_the_evaluations_of_its_work() {
    let definition = growing_equation_definition(false);
    let result = execute_observed(
        &definition,
        Pattern {
            term: internal_term(&definition, "start{}()"),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            max_simplification_iterations: 3,
            cut_point_rules: BTreeSet::from(["to-g".into()]),
            ..ExecutionOptions::default()
        },
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one cut-point leaf: {:?}", result.leaves);
    };
    let HaltReason::CutPointRule { next_states, .. } = &leaf.halt_reason else {
        panic!("expected a cut-point leaf: {:?}", leaf.halt_reason);
    };
    let [next] = next_states.as_slice() else {
        panic!("expected one proposed successor");
    };
    // The leaf carries none of the candidate's work; it records only the count its own state
    // owes, the cut-point leaf being an end at functional{}() constructors (kk:t400 and kk:t397
    // asked at an end, ruling a8, 2026-12-02; re-recorded from no diagnostics).
    assert_eq!(
        leaf.diagnostics,
        [
            BackendDiagnostic::ParameterReading(crate::support::ONE_VALUE),
            BackendDiagnostic::ParameterReading(crate::support::FUNCTIONAL_AXIOM),
        ],
        "{:?}",
        leaf.diagnostics
    );
    assert!(leaf.observations.is_empty(), "{:?}", leaf.observations);
    assert!(leaf.branch.is_empty());
    assert_eq!(next.diagnostics, [term_budget_exhausted(3)]);
    let stream = observed_stream(&next.observations);
    assert_eq!(
        stream.first(),
        Some(&Observed::Transition("to-g", TransitionClass::Rewrite))
    );
    assert!(
        stream.contains(&Observed::Evaluation(
            "grow",
            EvaluationClass::Simplification,
            1
        )),
        "{stream:?}"
    );
}

/// `start` rewrites to `g(a)` (`to-g`) and to `dead(a)` (`to-dead`). At a branch stop the
/// `dead` simplification refutes `to-dead`'s candidate, so `to-g`'s is the unique successor; its
/// normalization applies the `grow` simplification and exhausts a budget of 3. `dead` is declared
/// `functional` and its own equation's result is `\bottom` on `a`, so the refutation observes a
/// contradicted claim ([`is_dead_contradiction`]), which the path that rests on the removed
/// candidate carries.
fn pruned_to_growing_survivor_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} []
                symbol start{}() : SortS{} [constructor{}(), functional{}()]
                symbol a{}() : SortS{} [constructor{}(), functional{}()]
                symbol g{}(SortS{}) : SortS{} [function{}(), functional{}()]
                symbol dead{}(SortS{}) : SortS{} [function{}(), functional{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortS{}, R}(
                        g{}(X:SortS{}),
                        \and{SortS{}}(g{}(g{}(X:SortS{})), \top{SortS{}}())
                    )
                ) [label{}("grow"), simplification{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortS{}, R}(
                        dead{}(X:SortS{}),
                        \and{SortS{}}(a{}(), \bottom{SortS{}}())
                    )
                ) [label{}("dead"), simplification{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(start{}(), \top{SortS{}}()),
                    \and{SortS{}}(g{}(a{}()), \top{SortS{}}())
                ) [label{}("to-g")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(start{}(), \top{SortS{}}()),
                    \and{SortS{}}(dead{}(a{}()), \top{SortS{}}())
                ) [label{}("to-dead")]
            endmodule []"#,
    )
    .expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// Whether `diagnostic` records the contradicted claim of `dead(a)` (its equation `dead`), the
/// record the refutation of `to-dead`'s candidate leaves on the path.
fn is_dead_contradiction(definition: &BackendDefinition, diagnostic: &BackendDiagnostic) -> bool {
    let dead = internal_term(definition, "dead{}(a{}())");
    matches!(
        diagnostic,
        BackendDiagnostic::ContradictedClaim(claim)
            if claim.total().is_some_and(|total| {
                total.application == dead && total.label.as_deref() == Some("dead")
            })
    )
}

fn execute_pruned_to_growing_survivor(
    definition: &BackendDefinition,
    options: ExecutionOptions,
) -> (ExecutionResult, ExecutionResult) {
    let initial = Pattern {
        term: internal_term(definition, "start{}()"),
        constraints: Vec::new(),
    };
    let options = ExecutionOptions {
        branch_mode: ExecutionBranchMode::StopAtBranch,
        max_simplification_iterations: 3,
        ..options
    };
    (
        execute_observed(
            definition,
            initial.clone(),
            options.clone(),
            &ObservationOptions::all(),
        ),
        execute(definition, initial, options),
    )
}

/// The sole survivor of a branch stop is the state's unique successor, so a cut point on its
/// rule stops before it exactly as for a `Finished` step: the leaf is the parent state, and the
/// proposed successor owns the diagnostics and the evaluations of its normalization.
#[test]
fn a_sole_branch_survivor_on_a_cut_point_rule_is_a_proposed_successor() {
    let definition = pruned_to_growing_survivor_definition();
    let (result, unobserved) = execute_pruned_to_growing_survivor(
        &definition,
        ExecutionOptions {
            cut_point_rules: BTreeSet::from(["to-g".into()]),
            ..ExecutionOptions::default()
        },
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one cut-point leaf: {:?}", result.leaves);
    };
    assert_eq!(leaf.depth, 0);
    assert_eq!(leaf.pattern.term, internal_term(&definition, "start{}()"));
    let HaltReason::CutPointRule {
        rule, next_states, ..
    } = &leaf.halt_reason
    else {
        panic!("expected a cut-point halt: {:?}", leaf.halt_reason);
    };
    assert_eq!(rule, "to-g");
    let [next] = next_states.as_slice() else {
        panic!("expected one proposed successor");
    };
    // `dead`'s claim (`functional{}()` alone) is kk:t397's reading `functional-axiom`: the
    // contradiction of `dead(a)` that removes `to-dead` rests on that reading, which the leaf
    // records. Since ANSWERKIND-C (claims of a symbol whose one value rests on
    // `functional{}()` alone are checked), the contradiction is also recorded, holding under the
    // recorded reading, after it (re-recorded once; before, the reading stood in its place).
    let [reading, contradiction] = leaf.diagnostics.as_slice() else {
        panic!(
            "expected the reading and the contradiction: {:?}",
            leaf.diagnostics
        );
    };
    assert_eq!(
        reading,
        &BackendDiagnostic::ParameterReading(crate::support::FUNCTIONAL_AXIOM)
    );
    assert!(
        is_dead_contradiction(&definition, contradiction),
        "{contradiction:?}"
    );
    assert!(leaf.branch.is_empty());
    assert!(leaf.observations.is_empty(), "{:?}", leaf.observations);
    // The successor's normalization rests on the same reading (moved from the budget alone).
    assert_eq!(
        next.diagnostics,
        [
            BackendDiagnostic::ParameterReading(crate::support::FUNCTIONAL_AXIOM),
            term_budget_exhausted(3)
        ]
    );
    let stream = observed_stream(&next.observations);
    assert_eq!(
        stream.first(),
        Some(&Observed::Transition("to-g", TransitionClass::Rewrite))
    );
    assert!(
        stream.contains(&Observed::Evaluation(
            "grow",
            EvaluationClass::Simplification,
            1
        )),
        "{stream:?}"
    );
    let [discarded] = result.discarded.as_slice() else {
        panic!("expected the refuted candidate: {:?}", result.discarded);
    };
    assert_eq!(discarded.id.rule, "to-dead");
    assert_eq!(without_observations(result), unobserved);
}

/// A terminal rule stops after the sole survivor, as after a `Finished` step's successor: the
/// leaf is the successor, with its transition, its evaluations and its diagnostics.
#[test]
fn a_sole_branch_survivor_on_a_terminal_rule_ends_the_path_after_it() {
    let definition = pruned_to_growing_survivor_definition();
    let (result, unobserved) = execute_pruned_to_growing_survivor(
        &definition,
        ExecutionOptions {
            terminal_rules: BTreeSet::from(["to-g".into()]),
            ..ExecutionOptions::default()
        },
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one terminal leaf: {:?}", result.leaves);
    };
    assert_eq!(
        leaf.halt_reason,
        HaltReason::TerminalRule {
            rule: "to-g".into(),
            open: None
        }
    );
    assert_eq!(leaf.depth, 1);
    // As in `a_sole_branch_survivor_on_a_cut_point_rule_is_a_proposed_successor`: the reading
    // the contradiction rests on, in place of the ground contradiction's record. The terminal
    // leaf is an end, so it also records the count the step that introduced its constructors
    // owes, `one-value` (ruling a8, 2026-12-02; re-recorded), and, since ANSWERKIND-C, the
    // contradiction of `dead(a)` itself, holding under the recorded reading (re-recorded once).
    let [recorded @ .., contradiction] = leaf.diagnostics.as_slice() else {
        panic!("expected diagnostics: {:?}", leaf.diagnostics);
    };
    assert_eq!(
        recorded,
        [
            BackendDiagnostic::ParameterReading(crate::support::FUNCTIONAL_AXIOM),
            term_budget_exhausted(3),
            BackendDiagnostic::ParameterReading(crate::support::ONE_VALUE),
        ]
    );
    assert!(
        is_dead_contradiction(&definition, contradiction),
        "{contradiction:?}"
    );
    assert_observations_anchor_into_branch(leaf);
    let stream = observed(leaf);
    assert_eq!(
        stream.first(),
        Some(&Observed::Transition("to-g", TransitionClass::Rewrite))
    );
    assert!(
        stream.contains(&Observed::Evaluation(
            "grow",
            EvaluationClass::Simplification,
            1
        )),
        "{stream:?}"
    );
    assert_eq!(without_observations(result), unobserved);
}

/// An observed result with every observation output removed: the leaves' `branch` and
/// `observations`, the observations of the candidates their halts report, and `discarded`.
fn without_observations(mut result: ExecutionResult) -> ExecutionResult {
    result.discarded.clear();
    for leaf in &mut result.leaves {
        leaf.branch.clear();
        leaf.observations.clear();
        match &mut leaf.halt_reason {
            HaltReason::Branch {
                branches,
                remainder,
                ..
            } => {
                for applied in branches {
                    applied.observations.clear();
                }
                if let Some(remainder) = remainder {
                    remainder.observations.clear();
                }
            }
            HaltReason::CutPointRule { next_states, .. } => {
                for applied in next_states {
                    applied.observations.clear();
                }
            }
            _ => {}
        }
    }
    result
}

/// The reviewer's scenario: at a branch stop, `left`'s candidate simplifies to bottom and
/// `right`'s reduces by a function equation. `right` continues as the only successor and keeps
/// the evaluation of its normalization, anchored after its transition.
#[test]
fn a_single_surviving_branch_candidate_keeps_its_normalization_evaluations() {
    let definition = definition(
        r#"
            symbol dead{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    dead{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("dead"), \bottom{SortS{}}())
                )
            ) [label{}("dead"), simplification{}()]
            symbol value{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \top{R}()),
                \equals{SortS{}, R}(
                    value{}(),
                    \and{SortS{}}(\dv{SortS{}}("value"), \top{SortS{}}())
                )
            ) [label{}("value")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(dead{}(\dv{SortS{}}("left")))
            ) [label{}("left")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(value{}())
            ) [label{}("right")]
            "#,
    );
    let stop_at_branch = ExecutionOptions {
        branch_mode: ExecutionBranchMode::StopAtBranch,
        ..ExecutionOptions::default()
    };
    let result = execute_observed(
        &definition,
        subject(&definition, "start"),
        stop_at_branch.clone(),
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!(
            "expected the one viable candidate to continue: {:?}",
            result.leaves
        );
    };
    assert_eq!(leaf.depth, 1);
    assert_observations_anchor_into_branch(leaf);
    assert_eq!(
        observed(leaf).first(),
        Some(&Observed::Transition("right", TransitionClass::Rewrite))
    );
    assert!(
        observed(leaf).contains(&Observed::Evaluation(
            "value",
            EvaluationClass::FunctionEquation,
            1
        )),
        "{:?}",
        observed(leaf)
    );
    let [discarded] = result.discarded.as_slice() else {
        panic!(
            "expected the bottom candidate to be discarded: {:?}",
            result.discarded
        );
    };
    assert_eq!(discarded.id.rule, "left");

    // The transition is identified by the successor the rule built, as when every branch is
    // explored.
    let explored = execute_observed(
        &definition,
        subject(&definition, "start"),
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );
    assert!(
        explored
            .leaves
            .iter()
            .any(|explored| explored.branch == leaf.branch),
        "{:?}",
        explored.leaves
    );

    assert_eq!(
        without_observations(result),
        execute(&definition, subject(&definition, "start"), stop_at_branch)
    );
}

/// A branch halt reports its candidates without committing them; each carries the events it
/// would add to the parent's branch, and the leaf keeps only the parent's own.
#[test]
fn branch_halt_candidates_carry_their_own_evaluations() {
    let definition = evaluating_branch_definition();
    let initial = Pattern {
        term: internal_term(&definition, r#"wrap{}(value{}())"#),
        constraints: Vec::new(),
    };
    let stop_at_branch = ExecutionOptions {
        branch_mode: ExecutionBranchMode::StopAtBranch,
        ..ExecutionOptions::default()
    };
    let result = execute_observed(
        &definition,
        initial.clone(),
        stop_at_branch.clone(),
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one branch leaf: {:?}", result.leaves);
    };
    let HaltReason::Branch {
        branches,
        remainder: None,
        ..
    } = &leaf.halt_reason
    else {
        panic!("expected a branch halt: {:?}", leaf.halt_reason);
    };
    assert_eq!(
        observed(leaf),
        [Observed::Evaluation(
            "value",
            EvaluationClass::FunctionEquation,
            0
        )]
    );
    assert!(leaf.branch.is_empty());
    let streams = branches
        .iter()
        .map(|applied| observed_stream(&applied.observations))
        .collect::<Vec<_>>();
    assert_eq!(
        streams,
        [
            vec![
                Observed::Transition("left", TransitionClass::Rewrite),
                Observed::Evaluation("value", EvaluationClass::FunctionEquation, 1),
            ],
            vec![Observed::Transition("right", TransitionClass::Rewrite)],
        ]
    );

    assert_eq!(
        without_observations(result),
        execute(&definition, initial, stop_at_branch)
    );
}

/// A branch stop that leaves only the remainder continues on it with the evaluations of its
/// normalization, anchored after the remainder transition.
#[test]
fn a_single_surviving_remainder_keeps_its_normalization_evaluations() {
    let definition = remainder_evaluation_definition(false);
    let result = execute_observed_with_solver(
        &definition,
        symbolic_wrap(&definition),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
        &KnowledgeDecidesSolver,
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one branch leaf: {:?}", result.leaves);
    };
    let HaltReason::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = &leaf.halt_reason
    else {
        panic!(
            "expected a branch halt with a remainder: {:?}",
            leaf.halt_reason
        );
    };
    assert_eq!(branches.len(), 1);
    assert_eq!(
        observed_stream(&remainder.observations),
        [
            Observed::Transition("remainder:matched", TransitionClass::Remainder),
            Observed::Evaluation("sign", EvaluationClass::Simplification, 1),
        ]
    );
}

#[test]
fn depth_bound_leaf_anchors_its_normalization_at_its_branch_length() {
    let definition = evaluating_loop_definition();
    let result = execute_observed(
        &definition,
        subject(&definition, "start"),
        ExecutionOptions {
            max_depth: 2,
            ..ExecutionOptions::default()
        },
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one depth-bound leaf: {:?}", result.leaves);
    };
    assert!(matches!(
        leaf.halt_reason,
        HaltReason::DepthBound { open: None }
    ));
    assert_eq!(
        observed(leaf),
        [
            Observed::Transition("step", TransitionClass::Rewrite),
            Observed::Evaluation("value", EvaluationClass::FunctionEquation, 1),
            Observed::Transition("step", TransitionClass::Rewrite),
            Observed::Evaluation("value", EvaluationClass::FunctionEquation, 2),
        ]
    );
    assert_observations_anchor_into_branch(leaf);
}

#[test]
fn breadth_bound_leaves_carry_only_their_own_normalizations() {
    let definition = evaluating_branch_definition();
    let result = execute_observed(
        &definition,
        Pattern {
            term: internal_term(&definition, r#"wrap{}(value{}())"#),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            max_breadth: Some(1),
            ..ExecutionOptions::default()
        },
        &ObservationOptions::all(),
    );

    assert_eq!(result.leaves.len(), 2, "{:?}", result.leaves);
    let streams = result
        .leaves
        .iter()
        .inspect(|leaf| {
            assert!(matches!(leaf.halt_reason, HaltReason::BreadthBound));
            assert_observations_anchor_into_branch(leaf);
        })
        .map(observed)
        .collect::<Vec<_>>();
    for rule in ["left", "right"] {
        let expected = vec![
            Observed::Evaluation("value", EvaluationClass::FunctionEquation, 0),
            Observed::Transition(rule, TransitionClass::Rewrite),
        ];
        assert!(streams.contains(&expected), "{streams:?}");
    }
}

/// `left` reaches `"value"` through an evaluation and `right` reaches it directly; the equal
/// final leaves merge, and the survivor reports only its own branch's events.
#[test]
fn merged_equal_leaves_keep_only_the_survivors_events() {
    let definition = definition(
        r#"
            symbol value{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \top{R}()),
                \equals{SortS{}, R}(
                    value{}(),
                    \and{SortS{}}(\dv{SortS{}}("value"), \top{SortS{}}())
                )
            ) [label{}("value")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(value{}())
            ) [label{}("left")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("value"))
            ) [label{}("right")]
            "#,
    );
    let result = execute_observed(
        &definition,
        subject(&definition, "start"),
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected the equal leaves to merge: {:?}", result.leaves);
    };
    assert_observations_anchor_into_branch(leaf);
    let stream = observed(leaf);
    assert!(
        stream
            == [
                Observed::Transition("left", TransitionClass::Rewrite),
                Observed::Evaluation("value", EvaluationClass::FunctionEquation, 1),
            ]
            || stream == [Observed::Transition("right", TransitionClass::Rewrite)],
        "{stream:?}"
    );
}

/// Decides a condition only from path knowledge: with no known constraints every check is
/// indeterminate, so a higher-priority rule's requires leaves a remainder; once the remainder's
/// negated condition is known, conditional simplifications apply.
struct KnowledgeDecidesSolver;

impl SmtSolver for KnowledgeDecidesSolver {
    fn is_sat(
        &self,
        _predicates: &[Predicate],
        _substitution: &Substitution,
    ) -> Stoppable<Result<Satisfiability, SmtError>> {
        Ok(Ok(Satisfiability::Sat))
    }

    fn check_predicates(
        &self,
        known: &[Predicate],
        _substitution: &Substitution,
        _checked: &[Predicate],
    ) -> Stoppable<Result<Validity, SmtError>> {
        Ok(Ok(if known.is_empty() {
            Validity::Contingent
        } else {
            Validity::Valid
        }))
    }
}

/// `matched` rewrites `pair(X, S)` under the undecided condition `cond(X)`; the state's `sign(X)`
/// simplifies only under path knowledge, which the remainder `\not(cond(X) = true)` supplies.
/// `fallback`, when present, has a lower priority.
fn remainder_evaluation_definition(fallback: bool) -> BackendDefinition {
    let fallback = if fallback {
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(pair{}(X:SortS{}, S:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("fallback"))
            ) [label{}("fallback"), priority{}("50")]
        "#
    } else {
        ""
    };
    definition(&format!(
        r#"
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            symbol pair{{}}(SortS{{}}, SortS{{}}) : SortC{{}}
                [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol cond{{}}(SortS{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), no-evaluators{{}}()]
            symbol sign{{}}(SortS{{}}) : SortS{{}} [function{{}}(), total{{}}()]
            axiom{{R}} \implies{{R}}(
                \equals{{SortBool{{}}, R}}(cond{{}}(X:SortS{{}}), \dv{{SortBool{{}}}}("false")),
                \equals{{SortS{{}}, R}}(
                    sign{{}}(X:SortS{{}}),
                    \and{{SortS{{}}}}(\dv{{SortS{{}}}}("signed"), \top{{SortS{{}}}}())
                )
            ) [label{{}}("sign"), simplification{{}}()]
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(
                    pair{{}}(X:SortS{{}}, S:SortS{{}}),
                    \equals{{SortBool{{}}, SortC{{}}}}(cond{{}}(X:SortS{{}}), \dv{{SortBool{{}}}}("true"))
                ),
                done{{}}(\dv{{SortS{{}}}}("matched"))
            ) [label{{}}("matched"), priority{{}}("10")]
            {fallback}
        "#
    ))
}

fn symbolic_wrap(definition: &BackendDefinition) -> Pattern {
    Pattern {
        term: internal_term(definition, "pair{}(X:SortS{}, sign{}(X:SortS{}))"),
        constraints: Vec::new(),
    }
}

fn remainder_evaluation_execution(fallback: bool) -> ExecutionResult {
    let definition = remainder_evaluation_definition(fallback);
    let result = execute_observed_with_solver(
        &definition,
        symbolic_wrap(&definition),
        ExecutionOptions::default(),
        &KnowledgeDecidesSolver,
        &ObservationOptions::all(),
    );
    result
        .leaves
        .iter()
        .for_each(assert_observations_anchor_into_branch);
    result
}

/// The remainder of `matched` is normalized before `fallback` applies to it: that normalization
/// belongs to the state before the rewrite, so it is anchored at 0 on the fallback branch.
#[test]
fn priority_remainder_evaluation_is_anchored_before_the_lower_priority_rewrite() {
    let result = remainder_evaluation_execution(true);
    let streams = result.leaves.iter().map(observed).collect::<Vec<_>>();
    assert_eq!(streams.len(), 2, "{streams:?}");
    for expected in [
        vec![
            Observed::Evaluation("sign", EvaluationClass::Simplification, 0),
            Observed::Transition("fallback", TransitionClass::Rewrite),
        ],
        vec![Observed::Transition("matched", TransitionClass::Rewrite)],
    ] {
        assert!(streams.contains(&expected), "{streams:?}");
    }
}

/// Without a lower-priority rule the remainder is a branch of its own; its normalization follows
/// the remainder transition.
#[test]
fn retained_remainder_evaluation_is_anchored_after_the_remainder_transition() {
    let result = remainder_evaluation_execution(false);
    let streams = result.leaves.iter().map(observed).collect::<Vec<_>>();
    assert_eq!(streams.len(), 2, "{streams:?}");
    for expected in [
        vec![
            Observed::Transition("remainder:matched", TransitionClass::Remainder),
            Observed::Evaluation("sign", EvaluationClass::Simplification, 1),
        ],
        vec![Observed::Transition("matched", TransitionClass::Rewrite)],
    ] {
        assert!(streams.contains(&expected), "{streams:?}");
    }
}

/// Decides an implication only under knowledge that negates a condition on `cond`, which only a
/// remainder supplies, and calls every constraint set satisfiable: a rule's condition stays
/// undecided when it is attempted, and a remainder's simplification uses what its negation says.
/// It looks for the negated `cond` condition itself, not for any negation: a definedness the
/// knowledge assumes may be a negation too (`Y =/=Int 0` for a division, kk:t31-int-division).
struct RemainderKnowledgeSolver;

fn negates_a_cond_condition(predicate: &Predicate) -> bool {
    let applies_cond = |term: &Term| {
        matches!(
            term.kind(),
            TermKind::Application { symbol, .. } if symbol.name.as_ref() == "cond"
        )
    };
    let Predicate::Not(inner) = predicate else {
        return false;
    };
    match inner.as_ref() {
        Predicate::Equals(left, right) => applies_cond(left) || applies_cond(right),
        Predicate::Term(term) => applies_cond(term),
        _ => false,
    }
}

impl SmtSolver for RemainderKnowledgeSolver {
    fn is_sat(
        &self,
        _predicates: &[Predicate],
        _substitution: &Substitution,
    ) -> Stoppable<Result<Satisfiability, SmtError>> {
        Ok(Ok(Satisfiability::Sat))
    }

    fn check_predicates(
        &self,
        known: &[Predicate],
        _substitution: &Substitution,
        _checked: &[Predicate],
    ) -> Stoppable<Result<Validity, SmtError>> {
        Ok(Ok(if known.iter().any(negates_a_cond_condition) {
            Validity::Valid
        } else {
            Validity::Contingent
        }))
    }
}

/// A halt of a remainder successor names the rule that produced the state it remains of, the
/// path's latest rewrite: the remainder adds a remainder entry to the trace, not a rewrite.
/// `first` rewrites `start(X, divInt(10, d(X)))` to `pair(X, divInt(10, d(X)))`; `matched`
/// applies to it under the undecided `cond(X)`, and its remainder's knowledge
/// `\not(cond(X) = true)` lets `d(X) = 0` apply, so the remainder's term divides by zero and
/// the remainder ends `Trivial`, naming `first`, whether or not the trace is retained.
#[test]
fn a_remainder_successors_trivial_halt_names_the_rule_that_produced_its_state() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortT{} []
                symbol start{}(SortInt{}, SortInt{}) : SortT{} [constructor{}()]
                symbol pair{}(SortInt{}, SortInt{}) : SortT{} [constructor{}()]
                symbol done{}() : SortT{} [constructor{}()]
                hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
                symbol cond{}(SortInt{}) : SortBool{} [function{}(), total{}(), no-evaluators{}()]
                symbol d{}(SortInt{}) : SortInt{} [function{}(), total{}()]
                axiom{R} \implies{R}(
                    \equals{SortBool{}, R}(cond{}(X:SortInt{}), \dv{SortBool{}}("false")),
                    \equals{SortInt{}, R}(
                        d{}(X:SortInt{}),
                        \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}())
                    )
                ) [label{}("zero"), simplification{}()]
                axiom{} \rewrites{SortT{}}(
                    \and{SortT{}}(start{}(X:SortInt{}, Y:SortInt{}), \top{SortT{}}()),
                    \and{SortT{}}(pair{}(X:SortInt{}, Y:SortInt{}), \top{SortT{}}())
                ) [label{}("first")]
                axiom{} \rewrites{SortT{}}(
                    \and{SortT{}}(
                        pair{}(X:SortInt{}, Y:SortInt{}),
                        \equals{SortBool{}, SortT{}}(cond{}(X:SortInt{}), \dv{SortBool{}}("true"))
                    ),
                    \and{SortT{}}(done{}(), \top{SortT{}}())
                ) [label{}("matched")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = Pattern {
        term: internal_term(
            &definition,
            r#"start{}(X:SortInt{}, divInt{}(\dv{SortInt{}}("10"), d{}(X:SortInt{})))"#,
        ),
        constraints: Vec::new(),
    };
    fn steps(leaf: &ExecutionLeaf) -> Vec<(TraceKind, &str)> {
        leaf.trace
            .iter()
            .filter(|entry| entry.kind != TraceKind::Simplification)
            .map(|entry| (entry.kind, entry.unique_id.as_str()))
            .collect()
    }
    for retain_trace in [true, false] {
        let result = execute_with_solver(
            &definition,
            initial.clone(),
            ExecutionOptions {
                assume_initial_defined: true,
                retain_trace,
                ..ExecutionOptions::default()
            },
            &RemainderKnowledgeSolver,
        );
        let trivial = result
            .leaves
            .iter()
            .filter(|leaf| matches!(leaf.halt_reason, HaltReason::Trivial { depth: 1, .. }))
            .collect::<Vec<_>>();
        let [leaf] = trivial.as_slice() else {
            panic!("{retain_trace}: expected one trivial leaf after the step: {result:#?}");
        };
        let HaltReason::Trivial { rule_id, label, .. } = &leaf.halt_reason else {
            unreachable!()
        };
        if retain_trace {
            assert_eq!(
                steps(leaf),
                [
                    (TraceKind::Rewrite, "first"),
                    (TraceKind::Remainder, "matched")
                ],
                "{result:#?}"
            );
        }
        assert_eq!(
            rule_id.as_deref(),
            Some("first"),
            "{retain_trace}: {result:#?}"
        );
        assert_eq!(
            label.as_deref(),
            Some("first"),
            "{retain_trace}: {result:#?}"
        );
    }
}

#[test]
fn observed_search_anchors_evaluations_into_each_result_branch() {
    use k_rust_backend::search::{SearchOptions, search_graph_observed, search_paths_observed};

    let definition = evaluating_branch_definition();
    let initial = Pattern {
        term: internal_term(&definition, r#"wrap{}(value{}())"#),
        constraints: Vec::new(),
    };
    let states = search_graph_observed(
        &definition,
        initial.clone(),
        SearchOptions::default(),
        &ObservationOptions::all(),
    );
    assert_eq!(states.states.len(), 2, "{states:?}");
    for state in &states.states {
        assert_stream_anchors_into_branch(&state.branch, &state.observations);
        assert!(
            observed_stream(&state.observations).contains(&Observed::Evaluation(
                "value",
                EvaluationClass::FunctionEquation,
                0
            )),
            "{state:?}"
        );
    }

    let paths = search_paths_observed(
        &definition,
        initial,
        SearchOptions::default(),
        &ObservationOptions::all(),
    );
    assert_eq!(paths.witnesses.len(), 2, "{paths:?}");
    for witness in &paths.witnesses {
        assert_stream_anchors_into_branch(&witness.id, &witness.observations);
    }
    assert!(paths.witnesses.iter().any(|witness| {
        observed_stream(&witness.observations).contains(&Observed::Evaluation(
            "value",
            EvaluationClass::FunctionEquation,
            1,
        ))
    }));
}

/// `wrap("x") => wrap("y")` written once per location, all copies sharing one `UNIQUE_ID`.
fn x_to_y_definition(copies: &[(&str, &str)]) -> BackendDefinition {
    let axioms = copies
        .iter()
        .map(|(label, location)| {
            let label = if label.is_empty() {
                String::new()
            } else {
                format!(r#"label{{}}("{label}"), "#)
            };
            format!(
                r#"axiom{{}} \rewrites{{SortC{{}}}}(
                    \and{{SortC{{}}}}(wrap{{}}(\dv{{SortS{{}}}}("x")), \top{{SortC{{}}}}()),
                    wrap{{}}(\dv{{SortS{{}}}}("y"))
                ) [{label}UNIQUE'Unds'ID{{}}("x-to-y"),
                   org'Stop'kframework'Stop'attributes'Stop'Location{{}}("{location}"),
                   org'Stop'kframework'Stop'attributes'Stop'Source{{}}("Source(dup.k)")]"#
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    definition(&axioms)
}

fn stored_rewrite_origins(definition: &BackendDefinition) -> Vec<Vec<Option<&str>>> {
    definition
        .rewrite_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .map(|stored| {
            stored
                .rule
                .attributes
                .origins
                .iter()
                .map(|origin| origin.location.as_deref())
                .collect()
        })
        .collect()
}

fn observed_rules(leaf: &ExecutionLeaf) -> Vec<&str> {
    leaf.observations
        .iter()
        .map(|event| match event {
            ObservationEvent::Transition(observation) => observation.id.rule.as_str(),
            ObservationEvent::Uncommitted(_) => panic!("unexpected rollback"),
            ObservationEvent::Evaluation(_) => panic!("the definition has no equations"),
        })
        .collect()
}

#[test]
fn equal_rewrite_axioms_are_one_rule_that_lists_every_origin() {
    let single = x_to_y_definition(&[("", "Location(12,3,12,14)")]);
    let duplicated =
        x_to_y_definition(&[("", "Location(12,3,12,14)"), ("", "Location(13,3,13,14)")]);

    assert_eq!(
        stored_rewrite_origins(&single),
        [vec![Some("Location(12,3,12,14)")]]
    );
    assert_eq!(
        stored_rewrite_origins(&duplicated),
        [vec![
            Some("Location(12,3,12,14)"),
            Some("Location(13,3,13,14)")
        ]]
    );
    assert_eq!(duplicated.classified_axioms().len(), 1);
}

#[test]
fn equal_rewrite_axioms_report_no_branch_and_execute_as_one_copy() {
    let single = x_to_y_definition(&[("", "Location(12,3,12,14)")]);
    let duplicated =
        x_to_y_definition(&[("", "Location(12,3,12,14)"), ("", "Location(13,3,13,14)")]);
    for branch_mode in [
        ExecutionBranchMode::StopAtBranch,
        ExecutionBranchMode::ExploreAll,
    ] {
        let options = ExecutionOptions {
            branch_mode,
            ..ExecutionOptions::default()
        };
        let expected = execute(&single, subject(&single, "x"), options.clone());
        let actual = execute(&duplicated, subject(&duplicated, "x"), options);

        let [leaf] = actual.leaves.as_slice() else {
            panic!("expected one successor: {:?}", actual.leaves);
        };
        assert_eq!(leaf.pattern, subject(&duplicated, "y"));
        assert_eq!(leaf.depth, 1);
        assert!(!matches!(leaf.halt_reason, HaltReason::Branch { .. }));
        assert_eq!(actual, expected);
    }
}

#[test]
fn the_identity_of_equal_rewrite_axioms_is_observable() {
    let single = x_to_y_definition(&[("", "Location(12,3,12,14)")]);
    let duplicated =
        x_to_y_definition(&[("", "Location(12,3,12,14)"), ("", "Location(13,3,13,14)")]);
    let mut streams = Vec::new();
    for definition in [&single, &duplicated] {
        let options = ObservationOptions::with_rules(definition, ["x-to-y"])
            .expect("one stored rule carries the identity");
        let result = execute_observed(
            definition,
            subject(definition, "x"),
            ExecutionOptions::default(),
            &options,
        );
        let [leaf] = result.leaves.as_slice() else {
            panic!("expected one successor: {:?}", result.leaves);
        };
        assert_eq!(observed_rules(leaf), ["x-to-y"]);
        assert_eq!(leaf.branch.len(), 1);
        streams.push(leaf.observations.clone());
    }
    assert_eq!(streams[0], streams[1]);
}

#[test]
fn axioms_sharing_an_identity_but_not_a_label_stay_ambiguous() {
    let definition = x_to_y_definition(&[
        ("first", "Location(12,3,12,14)"),
        ("second", "Location(13,3,13,14)"),
    ]);

    assert_eq!(stored_rewrite_origins(&definition).len(), 2);
    assert_eq!(
        ObservationOptions::with_rules(&definition, ["x-to-y"]),
        Err(ObservationFilterError::AmbiguousRule("x-to-y".into()))
    );
}

/// Simplifications and definedness (`\ceil`) axioms are compared like rewrite axioms: one
/// renaming of the variables over the side condition, the left-hand side and the result at
/// once. `link(A) = R if C = "a"` is written as `(A, C, R)`; `(X, X, Y)` and `(P, P, Q)` are one
/// equation and store one rule with both origins, while `(X, Y, Y)` (the condition on the result,
/// equal to `(X, X, Y)` if the condition were renamed on its own) and `(X, X, X)` (`Z` would be
/// the image of both `X` and `Y`) have other instances and stay rules of their own.
#[test]
fn equal_simplification_and_ceil_axioms_are_one_rule_that_lists_every_origin() {
    let location = |line: usize| {
        format!(
            r#"org'Stop'kframework'Stop'attributes'Stop'Location{{}}("Location({line},1,{line},9)")"#
        )
    };
    let simplification = |[argument, condition, result]: [&str; 3], line| {
        format!(
            r#"axiom{{R}} \implies{{R}}(
                \equals{{SortS{{}}, R}}({condition}:SortS{{}}, \dv{{SortS{{}}}}("a")),
                \equals{{SortS{{}}, R}}(
                    link{{}}({argument}:SortS{{}}),
                    \and{{SortS{{}}}}({result}:SortS{{}}, \top{{SortS{{}}}}())
                )
            ) [simplification{{}}(), {}]"#,
            location(line)
        )
    };
    let ceil = |[argument, condition, result]: [&str; 3], line| {
        format!(
            r#"axiom{{R}} \implies{{R}}(
                \equals{{SortS{{}}, R}}({condition}:SortS{{}}, \dv{{SortS{{}}}}("a")),
                \equals{{R, R}}(
                    \ceil{{SortS{{}}, R}}(link{{}}({argument}:SortS{{}})),
                    \and{{R}}(\ceil{{SortS{{}}, R}}(injectiveFunction{{}}({result}:SortS{{}})), \top{{R}}())
                )
            ) [simplification{{}}(), {}]"#,
            location(line)
        )
    };
    let variants = [
        ["X", "X", "Y"],
        ["P", "P", "Q"],
        ["X", "Y", "Y"],
        ["X", "X", "X"],
    ];
    let axioms = variants
        .iter()
        .enumerate()
        .flat_map(|(index, variant)| {
            [
                simplification(*variant, index + 1),
                ceil(*variant, index + 11),
            ]
        })
        .collect::<Vec<_>>()
        .join("\n");
    let definition = definition(&axioms);

    fn origins(theory: &Theory) -> Vec<Vec<&str>> {
        let mut origins = theory
            .values()
            .flat_map(|priorities| priorities.values())
            .flatten()
            .map(|rule| {
                rule.attributes
                    .origins
                    .iter()
                    .map(|origin| origin.location.as_deref().unwrap())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        origins.sort();
        origins
    }
    assert_eq!(
        origins(definition.simplification_theory()),
        [
            vec!["Location(1,1,1,9)", "Location(2,1,2,9)"],
            vec!["Location(3,1,3,9)"],
            vec!["Location(4,1,4,9)"],
        ]
    );
    assert_eq!(
        origins(definition.ceil_theory()),
        [
            vec!["Location(11,1,11,9)", "Location(12,1,12,9)"],
            vec!["Location(13,1,13,9)"],
            vec!["Location(14,1,14,9)"],
        ]
    );
}

#[test]
fn rewrite_rule_applies_to_a_subject_that_mentions_its_variable_names() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(injectiveFunction{}(X:SortS{}))
            ) [label{}("unwrap")]
            "#,
    );
    let rules = definition
        .rewrite_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .collect::<Vec<_>>();
    let [rule] = rules.as_slice() else {
        panic!("expected one rewrite rule");
    };
    let variables = rule.lhs.attributes().variables.iter().collect::<Vec<_>>();
    let [rule_variable] = variables.as_slice() else {
        panic!("expected one rule variable");
    };
    let placeholder = Variable::new("Y", Sort::simple("SortS"));
    let shared = Substitution::from([(placeholder, Term::variable((*rule_variable).clone()))]);
    let instantiate = |source: &str| {
        let syntax = parse_pattern(source).expect("term should parse");
        k_rust_backend::substitution::substitute(
            &definition
                .admit_unverified(&syntax, &[])
                .internalize_term()
                .expect("term should internalize"),
            &shared,
        )
    };
    let subject = Pattern {
        term: instantiate("wrap{}(link{}(Y:SortS{}))"),
        constraints: Vec::new(),
    };

    let result = execute(
        &definition,
        subject,
        ExecutionOptions {
            max_depth: 1,
            ..ExecutionOptions::default()
        },
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one successor: {:?}", result.leaves);
    };
    assert_eq!(leaf.depth, 1);
    // The rule's `X` is bound to the subject's `link(V)`; the subject's `V` is not captured.
    assert_eq!(
        leaf.pattern.term,
        instantiate("done{}(injectiveFunction{}(link{}(Y:SortS{})))")
    );
}

#[test]
fn identical_executions_rename_a_clashing_rule_variable_identically() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(injectiveFunction{}(X:SortS{}))
            ) [label{}("unwrap")]
            "#,
    );
    let rule_variable = Variable::new("Rule#X", Sort::simple("SortS"));
    let subject = Pattern {
        term: k_rust_backend::substitution::substitute(
            &definition
                .admit_unverified(
                    &parse_pattern("wrap{}(link{}(Y:SortS{}))").expect("term should parse"),
                    &[],
                )
                .internalize_term()
                .expect("term should internalize"),
            &Substitution::from([(
                Variable::new("Y", Sort::simple("SortS")),
                Term::variable(rule_variable),
            )]),
        ),
        constraints: Vec::new(),
    };
    let run = || {
        let result = execute_observed(
            &definition,
            subject.clone(),
            ExecutionOptions {
                max_depth: 1,
                ..ExecutionOptions::default()
            },
            &ObservationOptions::all(),
        );
        let [leaf] = result.leaves.as_slice() else {
            panic!("expected one successor: {:?}", result.leaves);
        };
        let [ObservationEvent::Transition(observation)] = leaf.observations.as_slice() else {
            panic!("expected one rule application: {:?}", leaf.observations);
        };
        observation.bindings.clone()
    };

    let first = run();
    // Other renamings in between do not shift the names a later identical request mints.
    for _ in 0..3 {
        run();
    }
    let again = run();

    assert_eq!(first, again);
    assert_eq!(
        first
            .keys()
            .map(|variable| variable.name.as_ref())
            .collect::<Vec<_>>(),
        ["Rule#X!apart0"]
    );
}

#[test]
fn single_rewrite_emits_one_committed_observation() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("step")]
            "#,
    );
    let before = subject(&definition, "value");
    let result = execute_observed(
        &definition,
        before.clone(),
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one execution leaf");
    };
    let [ObservationEvent::Transition(observation)] = leaf.observations.as_slice() else {
        panic!(
            "expected one committed observation: {:?}",
            leaf.observations
        );
    };
    assert_eq!(observation.class, TransitionClass::Rewrite);
    assert_eq!(observation.id.rule, "step");
    assert_eq!(observation.id.target, PatternDigest::of(&observation.after));
    assert_eq!(observation.rule_label.as_deref(), Some("step"));
    assert_eq!(observation.bindings.len(), 1);
    assert!(observation.introduced_predicates.is_empty());
    assert_eq!(observation.before, before);
    assert_eq!(observation.after, leaf.pattern);
    assert!(observation.effects.is_empty());
}

#[test]
fn failed_side_condition_emits_no_committed_observation() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \bottom{SortC{}}()),
                done{}(\dv{SortS{}}("unreachable"))
            ) [label{}("failed")]
            "#,
    );
    let result = execute_observed(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );

    assert_eq!(result.leaves.len(), 1);
    assert!(result.leaves[0].observations.is_empty());
    assert!(result.leaves[0].branch.is_empty());
}

#[test]
fn sibling_branches_own_independent_ordered_streams() {
    let definition = unconditional_branch_definition();
    let result = execute_observed(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );

    assert_eq!(result.leaves.len(), 2);
    let streams = result
        .leaves
        .iter()
        .map(|leaf| {
            leaf.observations
                .iter()
                .map(|event| match event {
                    ObservationEvent::Transition(observation) => observation.id.rule.as_str(),
                    ObservationEvent::Evaluation(_) => panic!("the definition has no equations"),
                    ObservationEvent::Uncommitted(_) => panic!("unexpected rollback"),
                })
                .collect::<Vec<_>>()
        })
        .collect::<BTreeSet<_>>();
    assert_eq!(streams, BTreeSet::from([vec!["left"], vec!["right"]]));
    assert!(result.leaves.iter().all(|leaf| leaf.branch.len() == 1));
}

#[test]
fn observation_on_preserves_non_observation_outputs() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("step")]
            "#,
    );
    for (definition, initial) in [
        (definition, "value"),
        (converging_execution_definition(), "initial"),
    ] {
        for result_modality in [ResultModality::StateSet, ResultModality::PathSet] {
            let options = ExecutionOptions {
                result_modality,
                ..ExecutionOptions::default()
            };
            let initial = subject(&definition, initial);
            let expected = execute(&definition, initial.clone(), options.clone());
            let mut actual =
                execute_observed(&definition, initial, options, &ObservationOptions::all());

            assert!(!actual.leaves[0].observations.is_empty());
            for leaf in &mut actual.leaves {
                leaf.branch.clear();
                leaf.observations.clear();
            }
            assert_eq!(actual, expected, "{result_modality:?}");
        }
    }
}

/// A symbolic rule condition creates a conditional successor and a satisfiable remainder.
/// The successor's function equation has its own condition, so all three solver-sensitive
/// stages must take place regardless of observation.
fn solver_observation_definition() -> BackendDefinition {
    definition(
        r#"
            symbol checked{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(
                    \equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("expected")),
                    \and{R}(\in{SortS{}, R}(X0:SortS{}, X:SortS{}), \top{R}())
                ),
                \equals{SortS{}, R}(
                    checked{}(X0:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("checked")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("expected"))
                ),
                done{}(checked{}(X:SortS{}))
            ) [label{}("guarded")]
            "#,
    )
}

fn solver_observation_subject(definition: &BackendDefinition) -> Pattern {
    Pattern {
        term: internal_term(definition, "wrap{}(Y:SortS{})"),
        constraints: Vec::new(),
    }
}

fn solver_observation_script() -> ScriptedSolver {
    ScriptedSolver::new(
        std::iter::repeat_n(Ok(Satisfiability::Sat), 64),
        std::iter::repeat_n(Ok(Validity::Contingent), 64),
    )
}

fn assert_solver_observation_transcript(transcript: &[ScriptedQuery]) {
    assert!(
        transcript
            .iter()
            .filter(|query| matches!(query, ScriptedQuery::CheckPredicates { .. }))
            .count()
            >= 2,
        "rule and function conditions must both query the solver: {transcript:#?}"
    );
    assert!(
        transcript
            .iter()
            .any(|query| matches!(query, ScriptedQuery::IsSat { .. })),
        "the symbolic remainder must query satisfiability: {transcript:#?}"
    );
}

#[test]
fn execute_observation_preserves_solver_queries_and_results() {
    let definition = solver_observation_definition();
    let initial = solver_observation_subject(&definition);
    let options = ExecutionOptions {
        max_depth: 1,
        ..ExecutionOptions::default()
    };
    let baseline_solver = solver_observation_script();
    let baseline = execute_with_solver(
        &definition,
        initial.clone(),
        options.clone(),
        &baseline_solver,
    );
    let baseline_queries = baseline_solver.transcript.borrow().clone();
    assert_solver_observation_transcript(&baseline_queries);
    assert_eq!(baseline.leaves.len(), 2, "{baseline:#?}");
    assert!(
        baseline
            .leaves
            .iter()
            .any(|leaf| leaf.trace.iter().any(|entry| entry.unique_id == "checked"))
    );

    for observation in [
        ObservationOptions::all(),
        ObservationOptions::with_rules(&definition, ["guarded"]).unwrap(),
    ] {
        let solver = solver_observation_script();
        let mut observed = execute_observed_with_solver(
            &definition,
            initial.clone(),
            options.clone(),
            &solver,
            &observation,
        );
        assert_eq!(*solver.transcript.borrow(), baseline_queries);
        assert!(
            observed
                .leaves
                .iter()
                .any(|leaf| !leaf.observations.is_empty())
        );
        for leaf in &mut observed.leaves {
            leaf.branch.clear();
            leaf.observations.clear();
        }
        assert_eq!(observed, baseline);
    }
}

#[test]
fn search_graph_observation_preserves_solver_queries_and_results() {
    use k_rust_backend::search::{
        IncompleteSearch, SearchOptions, search_graph_observed_with_solver,
        search_graph_with_solver,
    };

    let definition = solver_observation_definition();
    let initial = solver_observation_subject(&definition);
    let options = SearchOptions {
        max_depth: 1,
        ..SearchOptions::default()
    };
    let baseline_solver = solver_observation_script();
    let baseline = search_graph_with_solver(
        &definition,
        initial.clone(),
        options.clone(),
        &baseline_solver,
    );
    let baseline_queries = baseline_solver.transcript.borrow().clone();
    assert_solver_observation_transcript(&baseline_queries);
    assert_eq!(baseline.states.len(), 2, "{baseline:#?}");
    assert!(
        baseline
            .states
            .iter()
            .any(|state| state.trace.iter().any(|entry| entry.unique_id == "checked"))
    );
    assert!(
        baseline
            .incomplete
            .iter()
            .all(|entry| matches!(entry, IncompleteSearch::DepthBound { .. }))
    );

    for observation in [
        ObservationOptions::all(),
        ObservationOptions::with_rules(&definition, ["guarded"]).unwrap(),
    ] {
        let solver = solver_observation_script();
        let mut observed = search_graph_observed_with_solver(
            &definition,
            initial.clone(),
            options.clone(),
            &solver,
            &observation,
        );
        assert_eq!(*solver.transcript.borrow(), baseline_queries);
        assert!(
            observed
                .states
                .iter()
                .any(|state| !state.observations.is_empty())
        );
        for state in &mut observed.states {
            state.branch.clear();
            state.observations.clear();
        }
        for entry in &mut observed.incomplete {
            let IncompleteSearch::DepthBound { state, .. } = entry else {
                panic!("unexpected incomplete search: {entry:#?}");
            };
            state.branch.clear();
            state.observations.clear();
        }
        assert_eq!(observed, baseline);
    }
}

#[test]
fn search_paths_observation_preserves_solver_queries_and_results() {
    use k_rust_backend::search::{
        IncompleteSearch, SearchOptions, search_paths_observed_with_solver,
        search_paths_with_solver,
    };

    let definition = solver_observation_definition();
    let initial = solver_observation_subject(&definition);
    let options = SearchOptions {
        max_depth: 1,
        ..SearchOptions::default()
    };
    let baseline_solver = solver_observation_script();
    let baseline = search_paths_with_solver(
        &definition,
        initial.clone(),
        options.clone(),
        &baseline_solver,
    );
    let baseline_queries = baseline_solver.transcript.borrow().clone();
    assert_solver_observation_transcript(&baseline_queries);
    assert_eq!(baseline.witnesses.len(), 2, "{baseline:#?}");
    assert!(baseline.witnesses.iter().any(|witness| {
        witness
            .trace
            .iter()
            .any(|entry| entry.unique_id == "checked")
    }));
    assert!(
        baseline
            .incomplete
            .iter()
            .all(|entry| matches!(entry, IncompleteSearch::DepthBound { .. }))
    );

    for observation in [
        ObservationOptions::all(),
        ObservationOptions::with_rules(&definition, ["guarded"]).unwrap(),
    ] {
        let solver = solver_observation_script();
        let mut observed = search_paths_observed_with_solver(
            &definition,
            initial.clone(),
            options.clone(),
            &solver,
            &observation,
        );
        assert_eq!(*solver.transcript.borrow(), baseline_queries);
        assert!(
            observed
                .witnesses
                .iter()
                .any(|witness| !witness.observations.is_empty())
        );
        for witness in &mut observed.witnesses {
            witness.observations.clear();
        }
        for entry in &mut observed.incomplete {
            let IncompleteSearch::DepthBound { state, .. } = entry else {
                panic!("unexpected incomplete search: {entry:#?}");
            };
            state.branch.clear();
            state.observations.clear();
        }
        assert_eq!(observed, baseline);
    }
}

#[test]
fn valid_observation_filter_suppresses_events_but_preserves_branch_identity() {
    let definition = unconditional_branch_definition();
    let options = ObservationOptions::with_rules(&definition, ["left"]).unwrap();
    let result = execute_observed(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions::default(),
        &options,
    );

    assert!(result.leaves.iter().all(|leaf| leaf.branch.len() == 1));
    assert_eq!(
        result
            .leaves
            .iter()
            .filter(|leaf| !leaf.observations.is_empty())
            .count(),
        1
    );
}

#[test]
fn initial_state_function_equation_is_an_evaluation_at_anchor_zero() {
    let definition = definition(
        r#"
            symbol value{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \top{R}()),
                \equals{SortS{}, R}(
                    value{}(),
                    \and{SortS{}}(
                        \dv{SortS{}}("value"),
                        \top{SortS{}}()
                    )
                )
            ) [label{}("value")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("step")]
            "#,
    );
    let initial = Pattern {
        term: internal_term(&definition, r#"wrap{}(value{}())"#),
        constraints: Vec::new(),
    };
    let result = execute_observed(
        &definition,
        initial,
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );

    assert_eq!(
        observed(&result.leaves[0]),
        [
            Observed::Evaluation("value", EvaluationClass::FunctionEquation, 0),
            Observed::Transition("step", TransitionClass::Rewrite),
        ]
    );
    assert_observations_anchor_into_branch(&result.leaves[0]);
}

#[test]
fn terminal_result_simplification_is_observed_in_order() {
    let definition = definition(
        r#"
            symbol identity{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    identity{}(X:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("identity"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(identity{}(\dv{SortS{}}("done")))
            ) [label{}("stop")]
            "#,
    );
    let result = execute_observed(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions {
            terminal_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
        &ObservationOptions::all(),
    );

    assert_eq!(
        observed(&result.leaves[0]),
        [
            Observed::Transition("stop", TransitionClass::Rewrite),
            Observed::Evaluation("identity", EvaluationClass::Simplification, 1),
        ]
    );
    assert_observations_anchor_into_branch(&result.leaves[0]);

    let filtered = execute_observed(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions {
            terminal_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
        &ObservationOptions::with_rules(&definition, ["identity"]).unwrap(),
    );
    assert_eq!(
        observed(&filtered.leaves[0]),
        [Observed::Evaluation(
            "identity",
            EvaluationClass::Simplification,
            1
        )]
    );
    assert_eq!(filtered.leaves[0].branch.len(), 1);
}

#[test]
fn terminal_result_resimplification_does_not_duplicate_an_effect() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortK{} []
                sort SortState{} []
                symbol initial{}() : SortState{} [constructor{}()]
                symbol done{}(SortK{}) : SortState{} [constructor{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), hook{}("IO.logString")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(initial{}(), \top{SortState{}}()),
                    done{}(log{}(\dv{SortString{}}("once")))
                ) [label{}("stop")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = definition
        .admit_unverified(&parse_pattern("initial{}()").unwrap(), &[])
        .internalize_pattern()
        .unwrap();
    let mut observed = Vec::new();

    let result = execute_with_solver_and_observer(
        &definition,
        initial,
        ExecutionOptions {
            terminal_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
        &NoSolver,
        |effect| observed.push(effect.clone()),
    );

    let expected = [BuiltinEffect::UserLog("once".into())];
    assert_eq!(result.leaves.len(), 1);
    assert!(matches!(
        result.leaves[0].halt_reason,
        HaltReason::TerminalRule { .. }
    ));
    assert_eq!(result.leaves[0].effects, expected);
    assert_eq!(result.effects, expected);
    assert_eq!(observed, expected);
}

#[test]
fn builtin_observation_owns_its_user_log_effect() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortK{} []
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), total{}(), hook{}("IO.logString")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = definition
        .admit_unverified(
            &parse_pattern(r#"log{}(\dv{SortString{}}("one line"))"#).unwrap(),
            &[],
        )
        .internalize_pattern()
        .unwrap();
    let result = execute_observed(
        &definition,
        initial.clone(),
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );

    let [ObservationEvent::Evaluation(observation)] = result.leaves[0].observations.as_slice()
    else {
        panic!("expected one builtin observation");
    };
    assert_eq!(observation.rule, "builtin:IO.logString");
    assert_eq!(observation.class, EvaluationClass::Builtin);
    assert_eq!(observation.anchor, 0);
    assert!(result.leaves[0].branch.is_empty());
    assert_eq!(observation.before, initial);
    assert_eq!(observation.after, result.leaves[0].pattern);
    assert_eq!(
        observation.effects,
        [BuiltinEffect::UserLog("one line".into())]
    );
    assert_eq!(observation.effects, result.effects);
}

#[test]
fn symbolic_remainder_emits_a_distinct_observation_class() {
    struct IndeterminateSatSolver;

    impl SmtSolver for IndeterminateSatSolver {
        fn is_sat(
            &self,
            _predicates: &[Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            _known: &[Predicate],
            _substitution: &Substitution,
            _checked: &[Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            Ok(Ok(Validity::Contingent))
        }
    }

    let definition = symbolic_remainder_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortInt{}),
                    \equals{SortBool{}, SortC{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                done{}(\dv{SortInt{}}("-1"))
            ) [label{}("negative")]
            "#,
    );
    let result = execute_observed_with_solver(
        &definition,
        symbolic_subject(&definition),
        ExecutionOptions::default(),
        &IndeterminateSatSolver,
        &ObservationOptions::all(),
    );

    let remainder = result
        .leaves
        .iter()
        .flat_map(|leaf| &leaf.observations)
        .find_map(|event| match event {
            ObservationEvent::Transition(observation)
                if observation.class == TransitionClass::Remainder =>
            {
                Some(observation)
            }
            ObservationEvent::Transition(_)
            | ObservationEvent::Evaluation(_)
            | ObservationEvent::Uncommitted(_) => None,
        })
        .expect("expected one retained symbolic remainder");
    assert_eq!(remainder.id.rule, "remainder:negative");
    assert_eq!(remainder.before, symbolic_subject(&definition));
    assert!(matches!(
        remainder.after.constraints.as_slice(),
        [Predicate::Not(_)]
    ));
}

#[test]
fn stops_at_a_rewrite_branch_when_requested() {
    let definition = unconditional_branch_definition();
    let initial = subject(&definition, "value");

    let result = execute(
        &definition,
        initial.clone(),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
    );

    assert_eq!(result.leaves.len(), 1);
    assert_eq!(result.leaves[0].pattern, initial);
    assert_eq!(result.leaves[0].depth, 0);
    let HaltReason::Branch {
        branches,
        remainder,
        ..
    } = &result.leaves[0].halt_reason
    else {
        panic!("expected an unconditional branch point");
    };
    assert_eq!(branches.len(), 2);
    assert!(remainder.is_none());
}

#[test]
fn stopped_branch_keeps_candidate_effects_out_of_the_committed_stream() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortK{} []
                symbol initial{}() : SortK{} [constructor{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), hook{}("IO.logString")]
                axiom{} \rewrites{SortK{}}(
                    \and{SortK{}}(initial{}(), \top{SortK{}}()),
                    log{}(\dv{SortString{}}("left"))
                ) [label{}("left")]
                axiom{} \rewrites{SortK{}}(
                    \and{SortK{}}(initial{}(), \top{SortK{}}()),
                    log{}(\dv{SortString{}}("right"))
                ) [label{}("right")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = definition
        .admit_unverified(&parse_pattern("initial{}()").unwrap(), &[])
        .internalize_pattern()
        .unwrap();

    let mut observed = Vec::new();
    let result = execute_with_solver_and_observer(
        &definition,
        initial,
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
        &NoSolver,
        |effect| observed.push(effect.clone()),
    );

    let HaltReason::Branch { branches, .. } = &result.leaves[0].halt_reason else {
        panic!("expected a branch point");
    };
    assert_eq!(
        branches
            .iter()
            .map(|branch| branch.effects.as_slice())
            .collect::<Vec<_>>(),
        [
            [BuiltinEffect::UserLog("left".into())].as_slice(),
            [BuiltinEffect::UserLog("right".into())].as_slice(),
        ]
    );
    assert!(result.leaves[0].effects.is_empty());
    assert!(result.effects.is_empty());
    assert!(observed.is_empty());
}

fn effectful_branch_definition() -> (BackendDefinition, Pattern) {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortK{} []
                sort SortState{} []
                symbol initial{}() : SortState{} [constructor{}()]
                symbol left{}(SortK{}) : SortState{} [constructor{}()]
                symbol right{}(SortK{}) : SortState{} [constructor{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), hook{}("IO.logString")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(initial{}(), \top{SortState{}}()),
                    left{}(log{}(\dv{SortString{}}("left")))
                ) [label{}("left")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(initial{}(), \top{SortState{}}()),
                    right{}(log{}(\dv{SortString{}}("right")))
                ) [label{}("right")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = definition
        .admit_unverified(&parse_pattern("initial{}()").unwrap(), &[])
        .internalize_pattern()
        .unwrap();
    (definition, initial)
}

#[test]
fn any_execution_commits_only_the_selected_candidate_effects() {
    let (definition, initial) = effectful_branch_definition();
    let mut observed = Vec::new();

    let result = execute_with_solver_and_observer(
        &definition,
        initial,
        ExecutionOptions {
            mode: ExecutionMode::Any,
            ..ExecutionOptions::default()
        },
        &NoSolver,
        |effect| observed.push(effect.clone()),
    );

    let expected = [BuiltinEffect::UserLog("left".into())];
    assert_eq!(result.leaves.len(), 1);
    assert_eq!(result.leaves[0].trace[0].label.as_deref(), Some("left"));
    assert_eq!(result.leaves[0].effects, expected);
    assert_eq!(result.effects, expected);
    assert_eq!(observed, expected);
}

#[test]
fn all_execution_returns_one_effect_transcript_per_leaf() {
    let (definition, initial) = effectful_branch_definition();
    let mut observed = Vec::new();

    let result = execute_with_solver_and_observer(
        &definition,
        initial,
        ExecutionOptions::default(),
        &NoSolver,
        |effect| observed.push(effect.clone()),
    );

    assert_eq!(result.leaves.len(), 2);
    assert_eq!(
        result
            .leaves
            .iter()
            .map(|leaf| (
                leaf.trace[0].label.as_deref().unwrap(),
                leaf.effects.as_slice(),
            ))
            .collect::<Vec<_>>(),
        [
            ("left", [BuiltinEffect::UserLog("left".into())].as_slice(),),
            ("right", [BuiltinEffect::UserLog("right".into())].as_slice(),),
        ]
    );
    assert!(result.effects.is_empty());
    assert!(observed.is_empty());
}

#[test]
fn normalizes_branch_payloads_before_reporting_branching() {
    let definition = definition(
        r#"
            symbol identity{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    identity{}(X:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("identity"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(identity{}(\dv{SortS{}}("left")))
            ) [label{}("left")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(identity{}(\dv{SortS{}}("right")))
            ) [label{}("right")]
            "#,
    );

    let result = execute(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
    );

    let HaltReason::Branch { branches, .. } = &result.leaves[0].halt_reason else {
        panic!("expected a normalized branch point");
    };
    assert_eq!(
        branches
            .iter()
            .map(|branch| match written_value(&branch.pattern.term) {
                Some(value) => value,
                None => panic!(
                    "branch payload was not normalized: {:?}",
                    branch.pattern.term
                ),
            })
            .collect::<Vec<_>>(),
        vec!["left", "right"]
    );
}

#[test]
fn continues_after_result_simplification_prunes_to_one_branch() {
    let definition = definition(
        r#"
            symbol dead{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    dead{}(X:SortS{}),
                    \and{SortS{}}(
                        \dv{SortS{}}("dead"),
                        \bottom{SortS{}}()
                    )
                )
            ) [label{}("dead"), simplification{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(dead{}(\dv{SortS{}}("left")))
            ) [label{}("left")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                done{}(\dv{SortS{}}("right"))
            ) [label{}("right")]
            "#,
    );

    let result = execute(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected the one viable branch to continue");
    };
    assert_eq!(leaf.depth, 1);
    assert_eq!(leaf.halt_reason, HaltReason::Stuck);
    assert_eq!(
        leaf.pattern.term,
        internal_term(&definition, r#"done{}(\dv{SortS{}}("right"))"#)
    );
}

#[test]
fn rolled_back_branch_effects_are_classified_without_committing() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortK{} []
                symbol initial{}() : SortK{} [constructor{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), hook{}("IO.logString")]
                symbol dead{}(SortK{}) : SortK{} [function{}(), total{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortK{}, R}(
                        dead{}(X:SortK{}),
                        \and{SortK{}}(X:SortK{}, \bottom{SortK{}}())
                    )
                ) [label{}("dead"), simplification{}()]
                axiom{} \rewrites{SortK{}}(
                    \and{SortK{}}(initial{}(), \top{SortK{}}()),
                    dead{}(log{}(\dv{SortString{}}("rolled back")))
                ) [label{}("left")]
                axiom{} \rewrites{SortK{}}(
                    \and{SortK{}}(initial{}(), \top{SortK{}}()),
                    dotk{}()
                ) [label{}("right")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = definition
        .admit_unverified(&parse_pattern("initial{}()").unwrap(), &[])
        .internalize_pattern()
        .unwrap();

    let result = execute_observed(
        &definition,
        initial,
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
        &ObservationOptions::all(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected the one viable branch to continue");
    };
    assert_eq!(leaf.depth, 1);
    assert_eq!(
        leaf.observations
            .iter()
            .map(|event| match event {
                ObservationEvent::Transition(observation) => observation.id.rule.as_str(),
                ObservationEvent::Evaluation(_) => panic!("the definition has no equations"),
                ObservationEvent::Uncommitted(_) => panic!("rollback leaked into leaf"),
            })
            .collect::<Vec<_>>(),
        ["right"]
    );
    assert!(result.effects.is_empty());
    let [discarded] = result.discarded.as_slice() else {
        panic!("expected one discarded transition: {:?}", result.discarded);
    };
    assert_eq!(discarded.id.rule, "left");
    assert_eq!(discarded.rule_label.as_deref(), Some("left"));
    assert_eq!(
        discarded.effects,
        [BuiltinEffect::UserLog("rolled back".into())]
    );
    assert_eq!(discarded.reason, UncommittedReason::RolledBack);
}

#[test]
fn failed_higher_priority_candidate_effects_are_only_uncommitted_diagnostics() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortK{} []
                symbol initial{}() : SortK{} [constructor{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), hook{}("IO.logString")]
                symbol dead{}(SortK{}) : SortK{} [function{}(), total{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortK{}, R}(
                        dead{}(X:SortK{}),
                        \and{SortK{}}(X:SortK{}, \bottom{SortK{}}())
                    )
                ) [label{}("dead"), simplification{}()]
                axiom{} \rewrites{SortK{}}(
                    \and{SortK{}}(initial{}(), \top{SortK{}}()),
                    dead{}(log{}(\dv{SortString{}}("failed high")))
                ) [label{}("high"), priority{}("10")]
                axiom{} \rewrites{SortK{}}(
                    \and{SortK{}}(initial{}(), \top{SortK{}}()),
                    log{}(\dv{SortString{}}("lower"))
                ) [label{}("low"), priority{}("50")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let initial = definition
        .admit_unverified(&parse_pattern("initial{}()").unwrap(), &[])
        .internalize_pattern()
        .unwrap();

    let result = execute_observed(
        &definition,
        initial,
        ExecutionOptions::default(),
        &ObservationOptions::all(),
    );

    assert_eq!(result.leaves.len(), 1);
    assert!(
        matches!(result.leaves[0].halt_reason, HaltReason::Trivial { .. }),
        "{result:#?}"
    );
    assert!(result.leaves[0].effects.is_empty());
    assert!(result.effects.is_empty());
    let [discarded] = result.discarded.as_slice() else {
        panic!("expected one failed candidate: {:?}", result.discarded);
    };
    assert_eq!(discarded.id.rule, "high");
    assert_eq!(discarded.rule_label.as_deref(), Some("high"));
    assert_eq!(
        discarded.effects,
        [BuiltinEffect::UserLog("failed high".into())]
    );
    assert_eq!(discarded.reason, UncommittedReason::RolledBack);
}

#[test]
fn explores_each_rewrite_branch_by_default() {
    let definition = unconditional_branch_definition();

    let result = execute(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions::default(),
    );
    assert_eq!(result.leaves.len(), 2);
    assert!(
        result
            .leaves
            .iter()
            .all(|leaf| leaf.depth == 1 && leaf.halt_reason == HaltReason::Stuck)
    );
    assert_eq!(
        result
            .leaves
            .iter()
            .map(|leaf| leaf.trace[0].label.as_deref().unwrap())
            .collect::<Vec<_>>(),
        vec!["left", "right"]
    );
}

#[test]
fn ordinary_execution_clones_prebuffered_input_into_each_branch() {
    let definition = unconditional_branch_definition();
    let input = ExecutionIoState::new(Vec::from(&b"prebuffered"[..]));

    let result = execute_with_io_state(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions::default(),
        input.clone(),
    );

    assert_eq!(result.leaves.len(), 2);
    assert!(result.leaves.iter().all(|leaf| leaf.io == input));
    assert!(result.leaves.iter().all(|leaf| leaf.io.cursor() == 0));
}

#[test]
fn console_write_and_putc_preserve_hook_order_and_exact_bytes() {
    let definition = console_io_definition("");
    let initial = console_pattern(
        &definition,
        r#"pair{}(
            write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("hé")),
            putc{}(\dv{SortInt{}}("2"), \dv{SortInt{}}("255"))
        )"#,
    );

    let result = execute_with_io_state(
        &definition,
        initial,
        ExecutionOptions::default(),
        ExecutionIoState::default(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one console leaf: {result:#?}");
    };
    assert_eq!(leaf.io.transcript().len(), 2);
    assert_eq!(leaf.io.transcript()[0].hook, "IO.write");
    assert_eq!(leaf.io.transcript()[0].descriptor, 1);
    // Each character is one byte, its code point (`é` is U+00E9), as `putc` writes 255 as one.
    assert_eq!(leaf.io.transcript()[0].bytes.as_ref(), [b'h', 0xe9]);
    assert_eq!(leaf.io.transcript()[1].hook, "IO.putc");
    assert_eq!(leaf.io.transcript()[1].descriptor, 2);
    assert_eq!(leaf.io.transcript()[1].bytes.as_ref(), [255]);
}

#[test]
fn console_getc_reads_unsigned_bytes_and_returns_eof() {
    let definition = console_io_definition("");
    let first = execute_with_io_state(
        &definition,
        console_pattern(&definition, r#"getc{}(\dv{SortInt{}}("0"))"#),
        ExecutionOptions::default(),
        ExecutionIoState::new(Vec::from(&b"\xff"[..])),
    );
    let TermKind::Injection { term, .. } = first.leaves[0].pattern.term.kind() else {
        panic!("getc result was not injected: {first:#?}");
    };
    assert!(matches!(term.kind(), TermKind::DomainValue { value, .. } if value == "255"));
    assert_eq!(first.leaves[0].io.cursor(), 1);

    let eof = execute_with_io_state(
        &definition,
        console_pattern(&definition, r#"getc{}(\dv{SortInt{}}("0"))"#),
        ExecutionOptions::default(),
        ExecutionIoState::default(),
    );
    let TermKind::Injection { term, .. } = eof.leaves[0].pattern.term.kind() else {
        panic!("EOF result was not injected: {eof:#?}");
    };
    assert!(
        matches!(term.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == "Lbl'Hash'EOF")
    );
    assert_eq!(eof.leaves[0].io.cursor(), 0);
}

#[test]
fn console_getc_consumes_sequential_reads_in_term_order() {
    let definition = console_io_definition("");
    let result = execute_with_io_state(
        &definition,
        console_pattern(
            &definition,
            r#"intPair{}(
                getc{}(\dv{SortInt{}}("0")),
                getc{}(\dv{SortInt{}}("0"))
            )"#,
        ),
        ExecutionOptions::default(),
        ExecutionIoState::new(Vec::from(&b"AB"[..])),
    );

    let TermKind::Application { arguments, .. } = result.leaves[0].pattern.term.kind() else {
        panic!("expected pair result: {result:#?}");
    };
    let values = arguments
        .iter()
        .map(|argument| match argument.kind() {
            TermKind::Injection { term, .. } => match term.kind() {
                TermKind::DomainValue { value, .. } => value.as_utf8().unwrap(),
                other => panic!("expected integer: {other:?}"),
            },
            other => panic!("expected injection: {other:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(values, ["65", "66"]);
    assert_eq!(result.leaves[0].io.cursor(), 2);
}

/// An execution with the default options runs in `EvaluationMode::Proof`, and still reads the
/// console: how many characters a `#read` returns is the file's, as the characters are, so a read
/// of two or more characters is no open value and is evaluated there too.
#[test]
fn a_default_options_execution_reads_two_or_more_console_characters() {
    assert_eq!(
        ExecutionOptions::default().evaluation,
        k_rust_backend::evaluation::EvaluationMode::Proof
    );
    let definition = console_io_definition("");
    let result = execute_with_io_state(
        &definition,
        console_pattern(
            &definition,
            r#"read{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("2"))"#,
        ),
        ExecutionOptions::default(),
        ExecutionIoState::new(b"ABC".to_vec()),
    );
    let TermKind::Injection { term, .. } = result.leaves[0].pattern.term.kind() else {
        panic!("read result was not injected: {result:#?}");
    };
    assert!(
        matches!(term.kind(), TermKind::DomainValue { value, .. } if value.as_utf8() == Ok("AB")),
        "{result:#?}"
    );
    assert_eq!(result.leaves[0].io.cursor(), 2);
}

/// A run with a console keeps no equation-condition verdict, also in `EvaluationMode::Proof` (an
/// execution with the default options), and an equation's condition is decided without the
/// console. `g(_) = 1 requires #getc(0) ==Int 97`, `g(_) = 2 [owise]` and `f(X) = 0 requires
/// g(0) +Int g(0) ==Int 3`, on the console "ba": no condition reads the console (`#getc` stays
/// unevaluated there, and the cursor stays at 0), and the run with default options gives the
/// leaves the run in `Execution` gives, where no verdict is kept.
#[test]
fn a_default_options_execution_with_a_console_serves_no_condition_verdict() {
    let equation = |symbol: &str, requires: &str, rhs: &str, attributes: &str| {
        format!(
            r#"
            axiom{{R}} \implies{{R}}(
                \and{{R}}(
                    \equals{{SortBool{{}}, R}}({requires}, \dv{{SortBool{{}}}}("true")),
                    \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, Y:SortInt{{}}), \top{{R}}())
                ),
                \equals{{SortInt{{}}, R}}(
                    {symbol}{{}}(X0:SortInt{{}}),
                    \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())
                )
            ) [{attributes}]"#
        )
    };
    let axioms = format!(
        r#"
        hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
        hooked-symbol getcInt{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), hook{{}}("IO.getc")]
        hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
            [function{{}}(), total{{}}(), hook{{}}("INT.eq")]
        hooked-symbol plusInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
            [function{{}}(), total{{}}(), hook{{}}("INT.add")]
        symbol g{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
        symbol f{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
        symbol out{{}}(SortInt{{}}) : SortK{{}} [constructor{{}}(), total{{}}()]
        {g_a}
        {g_owise}
        {f}
        axiom{{}} \rewrites{{SortK{{}}}}(
            \and{{SortK{{}}}}(initial{{}}(), \top{{SortK{{}}}}()),
            out{{}}(f{{}}(\dv{{SortInt{{}}}}("1")))
        ) [label{{}}("start")]
        "#,
        g_a = equation(
            "g",
            r#"eqInt{}(getcInt{}(\dv{SortInt{}}("0")), \dv{SortInt{}}("97"))"#,
            r#"\dv{SortInt{}}("1")"#,
            r#"label{}("g-a")"#,
        ),
        g_owise = equation(
            "g",
            r#"\dv{SortBool{}}("true")"#,
            r#"\dv{SortInt{}}("2")"#,
            r#"label{}("g-owise"), owise{}()"#,
        ),
        f = equation(
            "f",
            r#"eqInt{}(plusInt{}(g{}(\dv{SortInt{}}("0")), g{}(\dv{SortInt{}}("0"))), \dv{SortInt{}}("3"))"#,
            r#"\dv{SortInt{}}("0")"#,
            r#"label{}("f")"#,
        ),
    );
    let definition = console_io_definition(&axioms);
    let run = |evaluation| {
        execute_with_io_state(
            &definition,
            console_pattern(&definition, "initial{}()"),
            ExecutionOptions {
                evaluation,
                ..ExecutionOptions::default()
            },
            ExecutionIoState::new(b"ba".to_vec()),
        )
    };
    let proof = run(ExecutionOptions::default().evaluation);
    let execution = run(k_rust_backend::evaluation::EvaluationMode::Execution);
    let leaves = |result: &ExecutionResult| {
        result
            .leaves
            .iter()
            .map(|leaf| {
                (
                    leaf.pattern.clone(),
                    leaf.halt_reason.clone(),
                    leaf.io.cursor(),
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        leaves(&proof),
        leaves(&execution),
        "{proof:#?}\n{execution:#?}"
    );
    assert!(!proof.leaves.is_empty(), "{proof:#?}");
    assert!(
        proof.leaves.iter().all(|leaf| leaf.io.cursor() == 0),
        "{proof:#?}"
    );
    assert!(
        proof
            .unsupported_hooks
            .iter()
            .all(|unevaluated| unevaluated.hook == "IO.getc"),
        "{proof:#?}"
    );
}

#[test]
fn console_read_preserves_arbitrary_short_reads_and_utf8_boundaries() {
    let definition = console_io_definition("");
    let short = execute_with_io_state(
        &definition,
        console_pattern(
            &definition,
            r#"read{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("20"))"#,
        ),
        ExecutionOptions::default(),
        ExecutionIoState::new(vec![0xff, 0x80, 0x00, b'A']),
    );
    let TermKind::Injection { term, .. } = short.leaves[0].pattern.term.kind() else {
        panic!("read result was not injected: {short:#?}");
    };
    // Each byte read is one character, the code point of its value.
    assert!(matches!(
        term.kind(),
        TermKind::DomainValue { value, .. }
            if value.as_utf8() == Ok("\u{ff}\u{80}\u{0}A")
    ));
    assert_eq!(short.leaves[0].io.cursor(), 4);

    let eof = execute_with_io_state(
        &definition,
        console_pattern(
            &definition,
            r#"read{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("4"))"#,
        ),
        ExecutionOptions::default(),
        ExecutionIoState::default(),
    );
    let TermKind::Injection { term, .. } = eof.leaves[0].pattern.term.kind() else {
        panic!("read EOF result was not injected: {eof:#?}");
    };
    assert!(matches!(term.kind(), TermKind::DomainValue { value, .. } if value.is_empty()));
    assert_eq!(eof.leaves[0].io.cursor(), 0);

    let first = execute_with_io_state(
        &definition,
        console_pattern(
            &definition,
            r#"read{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1"))"#,
        ),
        ExecutionOptions::default(),
        ExecutionIoState::new("é".as_bytes().to_vec()),
    );
    let TermKind::Injection { term, .. } = first.leaves[0].pattern.term.kind() else {
        panic!("first split read was not injected: {first:#?}");
    };
    assert!(matches!(
        term.kind(),
        TermKind::DomainValue { value, .. } if value.as_utf8() == Ok("\u{c3}")
    ));
    assert_eq!(first.leaves[0].io.cursor(), 1);

    let second = execute_with_io_state(
        &definition,
        console_pattern(
            &definition,
            r#"read{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1"))"#,
        ),
        ExecutionOptions::default(),
        first.leaves[0].io.clone(),
    );
    let TermKind::Injection { term, .. } = second.leaves[0].pattern.term.kind() else {
        panic!("second split read was not injected: {second:#?}");
    };
    assert!(matches!(
        term.kind(),
        TermKind::DomainValue { value, .. } if value.as_utf8() == Ok("\u{a9}")
    ));
    assert_eq!(second.leaves[0].io.cursor(), 2);
}

/// `IO.write` writes each character as one byte, its code point, as `IO.putc` writes one; a code
/// point above 255 is no byte, and the write is the unsupported-hook outcome `IO.putc` gives a
/// value above 255.
#[test]
fn console_write_of_a_code_point_above_255_is_unsupported() {
    let definition = console_io_definition("");
    let result = execute_with_io_state(
        &definition,
        console_pattern(
            &definition,
            r#"write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("a\u0101"))"#,
        ),
        ExecutionOptions::default(),
        ExecutionIoState::default(),
    );
    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one console leaf: {result:#?}");
    };
    assert!(
        matches!(
            &leaf.halt_reason,
            HaltReason::Simplification(SimplificationError::UnsupportedHook { hook, .. })
                if hook == "IO.write"
        ),
        "{leaf:#?}"
    );
    assert!(leaf.io.transcript().is_empty());
}

#[test]
fn console_write_reproduces_bytes_returned_by_read() {
    let definition = console_io_definition("");
    let read = execute_with_io_state(
        &definition,
        console_pattern(
            &definition,
            r#"read{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("4"))"#,
        ),
        ExecutionOptions::default(),
        ExecutionIoState::new(vec![0xff, 0x80, 0x00, b'A']),
    );
    let TermKind::Injection { term, .. } = read.leaves[0].pattern.term.kind() else {
        panic!("read result was not injected: {read:#?}");
    };
    let TermKind::DomainValue { value, .. } = term.kind() else {
        panic!("read payload was not a domain value: {read:#?}");
    };
    let write = Pattern {
        term: Term::application(
            definition.symbols()["write"].clone(),
            Vec::new(),
            vec![
                Term::raw_domain_value(Sort::builtin(BuiltinSort::Int), "1"),
                Term::raw_domain_value(Sort::builtin(BuiltinSort::String), value.clone()),
            ],
        ),
        constraints: Vec::new(),
    };
    let written = execute_with_io_state(
        &definition,
        write,
        ExecutionOptions::default(),
        read.leaves[0].io.clone(),
    );

    assert_eq!(written.leaves[0].io.cursor(), 4);
    assert_eq!(written.leaves[0].io.transcript().len(), 1);
    assert_eq!(
        written.leaves[0].io.transcript()[0].bytes.as_ref(),
        [0xff, 0x80, 0x00, b'A']
    );
}

#[test]
fn console_hooks_reject_wrong_direction_and_symbolic_descriptors_without_mutation() {
    let definition = console_io_definition("");
    for pattern in [
        r#"getc{}(\dv{SortInt{}}("1"))"#,
        r#"read{}(\dv{SortInt{}}("2"), \dv{SortInt{}}("1"))"#,
        r#"putc{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("65"))"#,
        r#"write{}(\dv{SortInt{}}("0"), \dv{SortString{}}("x"))"#,
        r#"getc{}(\dv{SortInt{}}("3"))"#,
        r#"write{}(\dv{SortInt{}}("3"), \dv{SortString{}}("x"))"#,
        r#"putc{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("256"))"#,
        r#"putc{}(\dv{SortInt{}}("2"), \dv{SortInt{}}("-1"))"#,
    ] {
        let result = execute_with_io_state(
            &definition,
            console_pattern(&definition, pattern),
            ExecutionOptions::default(),
            ExecutionIoState::new(Vec::from(&b"input"[..])),
        );
        assert!(matches!(
            result.leaves[0].halt_reason,
            HaltReason::Simplification(SimplificationError::UnsupportedHook { .. })
        ));
        assert_eq!(result.leaves[0].io.cursor(), 0);
        assert!(result.leaves[0].io.transcript().is_empty());
    }

    let symbolic = console_pattern(&definition, "getc{}(D:SortInt{})");
    let result = execute_with_io_state(
        &definition,
        symbolic.clone(),
        ExecutionOptions::default(),
        ExecutionIoState::new(Vec::from(&b"input"[..])),
    );
    assert_eq!(result.leaves[0].pattern, symbolic);
    assert_eq!(result.leaves[0].io.cursor(), 0);
    assert!(result.leaves[0].io.transcript().is_empty());
}

#[test]
fn pure_execution_does_not_enable_console_hooks() {
    let definition = console_io_definition("");
    let initial = console_pattern(
        &definition,
        r#"write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("hidden"))"#,
    );

    let result = execute(&definition, initial, ExecutionOptions::default());

    assert!(matches!(
        result.leaves[0].halt_reason,
        HaltReason::Simplification(SimplificationError::UnsupportedHook { ref hook, .. })
            if hook == "IO.write"
    ));
    assert!(result.leaves[0].io.transcript().is_empty());
}

#[test]
fn search_does_not_enable_console_hooks() {
    let definition = console_io_definition("");
    let result = k_rust_backend::search::search_graph(
        &definition,
        console_pattern(
            &definition,
            r#"write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("hidden"))"#,
        ),
        k_rust_backend::search::SearchOptions::default(),
    );

    assert!(result.states.is_empty());
    assert!(matches!(
        result.incomplete.as_slice(),
        [k_rust_backend::search::IncompleteSearch::Simplification {
            error: SimplificationError::UnsupportedHook { hook, .. },
            ..
        }] if hook == "IO.write"
    ));
}

/// `pair(add(checked(X), 1), 0)` with a symbolic `X`: simplifying `checked(X)` asks the solver
/// whether `checked`'s condition `0 <Int X` holds, and the enclosing `add` is a native hook
/// evaluated right after its argument in the same simplification round. A solver that cancels
/// the request while answering that query therefore makes the hook, not a fixed-point round
/// head, the first point that observes the cancellation.
fn hook_observed_cancellation_definition() -> BackendDefinition {
    definition(
        r#"
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            symbol pair{}(SortInt{}, SortInt{}) : SortS{}
                [function{}(), total{}(), injective{}(), no-evaluators{}()]
            symbol checked{}(SortInt{}) : SortInt{} [function{}(), total{}()]
            hooked-symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
            hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
            axiom{R} \implies{R}(
                \and{R}(
                    \equals{SortBool{}, R}(
                        lt{}(\dv{SortInt{}}("0"), X:SortInt{}),
                        \dv{SortBool{}}("true")
                    ),
                    \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())
                ),
                \equals{SortInt{}, R}(
                    checked{}(X0:SortInt{}),
                    \and{SortInt{}}(X:SortInt{}, \top{SortInt{}}())
                )
            ) [label{}("checked")]
            "#,
    )
}

#[test]
fn search_reports_a_cancellation_observed_by_a_hook_as_cancelled() {
    let definition = hook_observed_cancellation_definition();
    let initial = definition
        .admit_unverified(
            &parse_pattern(
                r#"pair{}(add{}(checked{}(X:SortInt{}), \dv{SortInt{}}("1")), \dv{SortInt{}}("0"))"#,
            )
            .unwrap(),
            &[],
        )
        .internalize_pattern()
        .unwrap();
    let token = CancellationToken::new();
    let solver = ScriptedSolver::new(
        std::iter::repeat_n(Ok(Satisfiability::Sat), 8),
        std::iter::repeat_n(Ok(Validity::Contingent), 8),
    )
    .cancelling_at(0, token.clone());

    let result = token.scope(|| {
        k_rust_backend::search::search_graph_with_solver(
            &definition,
            initial,
            k_rust_backend::search::SearchOptions::default(),
            &solver,
        )
    });

    let transcript = solver.transcript.borrow().clone();
    assert!(
        matches!(
            transcript.as_slice(),
            [ScriptedQuery::CheckPredicates { .. }]
        ),
        "the condition query is the only solver call: {transcript:#?}"
    );
    assert!(result.states.is_empty(), "{result:#?}");
    let [
        k_rust_backend::search::IncompleteSearch::Stopped {
            state,
            cause: StopCause::Cancelled,
        },
    ] = result.incomplete.as_slice()
    else {
        panic!("expected cancellation, found {:#?}", result.incomplete);
    };
    assert_eq!(state.depth, 0);
}

/// `wrap(X) => "done" requires X == "expected"`: from `wrap(Y)` the rule's condition is a solver
/// query, and when it is undecided the priority group's remainder is a second one.
fn guarded_search_definition() -> BackendDefinition {
    definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("expected"))
                ),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("guarded")]
            "#,
    )
}

/// Search `wrap(Y)` with `solver` under `token`, which the solver cancels.
fn search_guarded_under(
    solver: &ScriptedSolver,
    token: &CancellationToken,
) -> k_rust_backend::search::SearchResult {
    let definition = guarded_search_definition();
    let initial = Pattern {
        term: internal_term(&definition, "wrap{}(Y:SortS{})"),
        constraints: Vec::new(),
    };
    token.scope(|| {
        k_rust_backend::search::search_graph_with_solver(
            &definition,
            initial,
            k_rust_backend::search::SearchOptions::default(),
            solver,
        )
    })
}

#[test]
fn search_reports_a_cancellation_observed_by_the_requires_check_as_cancelled() {
    // The cancellation arrives while the solver decides the rule's condition, so the solver's
    // poll returns the stop instead of an answer; the condition is not decided at all.
    let token = CancellationToken::new();
    let solver = ScriptedSolver::new(std::iter::empty(), std::iter::empty())
        .cancelling_at(0, token.clone())
        .polling();

    let result = search_guarded_under(&solver, &token);

    let transcript = solver.transcript.borrow().clone();
    assert!(
        matches!(
            transcript.as_slice(),
            [ScriptedQuery::CheckPredicates { .. }]
        ),
        "the condition query is the only solver call: {transcript:#?}"
    );
    assert!(result.states.is_empty(), "{result:#?}");
    let [
        k_rust_backend::search::IncompleteSearch::Stopped {
            state,
            cause: StopCause::Cancelled,
        },
    ] = result.incomplete.as_slice()
    else {
        panic!("expected cancellation, found {:#?}", result.incomplete);
    };
    assert_eq!(state.depth, 0);
}

#[test]
fn search_reports_a_cancellation_observed_by_the_remainder_check_as_cancelled() {
    // The condition is undecided on its own merits, so the rule applies under it and the
    // group's remainder `Y =/= "expected"` goes to the solver; the cancellation arrives during
    // that satisfiability query, which therefore returns the stop instead of an answer.
    let token = CancellationToken::new();
    let solver = ScriptedSolver::new(std::iter::empty(), [Ok(Validity::Contingent)])
        .cancelling_at(1, token.clone())
        .polling();

    let result = search_guarded_under(&solver, &token);

    let transcript = solver.transcript.borrow().clone();
    assert!(
        matches!(
            transcript.as_slice(),
            [
                ScriptedQuery::CheckPredicates { .. },
                ScriptedQuery::IsSat { .. }
            ]
        ),
        "the condition and remainder queries are the only solver calls: {transcript:#?}"
    );
    assert!(result.states.is_empty(), "{result:#?}");
    let [
        k_rust_backend::search::IncompleteSearch::Stopped {
            state,
            cause: StopCause::Cancelled,
        },
    ] = result.incomplete.as_slice()
    else {
        panic!("expected cancellation, found {:#?}", result.incomplete);
    };
    assert_eq!(state.depth, 0);
}

/// `wrap(Y)` under `0 <Int X` and `X <Int 0`: `wrap` has no rewrite rule, so the state is final,
/// but its constraints are contradictory, so it is no reachable state. The solver refutes them
/// only while the reported copy of the final state is simplified.
fn contradictory_final_state_definition() -> BackendDefinition {
    definition(
        r#"
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
            "#,
    )
}

fn contradictory_final_state(definition: &BackendDefinition) -> Pattern {
    let lt = |left: &str, right: &str| {
        Predicate::Equals(
            internal_term(definition, &format!("lt{{}}({left}, {right})")),
            internal_term(definition, r#"\dv{SortBool{}}("true")"#),
        )
    };
    Pattern {
        term: internal_term(definition, "wrap{}(Y:SortS{})"),
        constraints: vec![
            lt(r#"\dv{SortInt{}}("0")"#, "X:SortInt{}"),
            lt("X:SortInt{}", r#"\dv{SortInt{}}("0")"#),
        ],
    }
}

/// A solver that cancels `token` while answering its first query and polls for a stop before
/// answering each, as a solver polls before each attempt, so that under `token` it answers no
/// query.
fn solver_cancelling_at_first_query(token: &CancellationToken) -> ScriptedSolver {
    ScriptedSolver::new(std::iter::empty(), std::iter::empty())
        .cancelling_at(0, token.clone())
        .polling()
}

#[test]
fn search_does_not_publish_a_final_state_whose_externalisation_observed_a_cancellation() {
    let definition = contradictory_final_state_definition();

    // Control: a solver that refutes the constraints leaves no final state, and the search is
    // complete.
    let refuting = ScriptedSolver::new(
        std::iter::repeat_n(Ok(Satisfiability::Unsat), 16),
        std::iter::repeat_n(Ok(Validity::Refuted), 16),
    );
    let control = k_rust_backend::search::search_graph_with_solver(
        &definition,
        contradictory_final_state(&definition),
        k_rust_backend::search::SearchOptions::default(),
        &refuting,
    );
    assert!(control.states.is_empty(), "{control:#?}");
    assert!(control.incomplete.is_empty(), "{control:#?}");

    // The cancellation arrives during the first query that could refute the constraints, so the
    // constraints are kept rather than refuted: the state is not known to be reachable and the
    // search did not finish deciding it.
    let token = CancellationToken::new();
    let solver = solver_cancelling_at_first_query(&token);
    let result = token.scope(|| {
        k_rust_backend::search::search_graph_with_solver(
            &definition,
            contradictory_final_state(&definition),
            k_rust_backend::search::SearchOptions::default(),
            &solver,
        )
    });

    assert!(token.is_cancelled());
    assert!(result.states.is_empty(), "{result:#?}");
    let [
        k_rust_backend::search::IncompleteSearch::Stopped {
            state,
            cause: StopCause::Cancelled,
        },
    ] = result.incomplete.as_slice()
    else {
        panic!("expected cancellation, found {:#?}", result.incomplete);
    };
    assert_eq!(state.depth, 0);
}

#[test]
fn path_search_does_not_publish_a_final_witness_whose_externalisation_observed_a_cancellation() {
    let definition = contradictory_final_state_definition();
    let token = CancellationToken::new();
    let solver = solver_cancelling_at_first_query(&token);
    let result = token.scope(|| {
        k_rust_backend::search::search_paths_with_solver(
            &definition,
            contradictory_final_state(&definition),
            k_rust_backend::search::SearchOptions::default(),
            &solver,
        )
    });

    assert!(token.is_cancelled());
    assert!(result.witnesses.is_empty(), "{result:#?}");
    let [
        k_rust_backend::search::IncompleteSearch::Stopped {
            state,
            cause: StopCause::Cancelled,
        },
    ] = result.incomplete.as_slice()
    else {
        panic!("expected cancellation, found {:#?}", result.incomplete);
    };
    assert_eq!(state.depth, 0);
}

/// Search publishes a result only from a simplification that returned its answer, and publishes
/// one whose answers all arrived before a cancellation (30ab51f9 and the `step_observed` /
/// `Ok(_) if cancelled` flag reads it no longer needs): the stop reaches search on the outer layer
/// of the result's simplification, and nothing reads the request's flag after it returned.
#[test]
fn search_publishes_a_final_state_exactly_when_its_externalisation_answered() {
    let definition = contradictory_final_state_definition();
    let answering = || {
        ScriptedSolver::new(
            std::iter::repeat_n(Ok(Satisfiability::Sat), 16),
            std::iter::repeat_n(Ok(Validity::Contingent), 16),
        )
    };
    let search_with = |search_type, solver: &ScriptedSolver, token: &CancellationToken| {
        token.scope(|| {
            k_rust_backend::search::search_graph_with_solver(
                &definition,
                contradictory_final_state(&definition),
                k_rust_backend::search::SearchOptions {
                    search_type,
                    ..k_rust_backend::search::SearchOptions::default()
                },
                solver,
            )
        })
    };
    let search = |solver: &ScriptedSolver, token: &CancellationToken| {
        search_with(k_rust_backend::search::SearchType::Final, solver, token)
    };

    // Control: the state's loop-head simplification and its (stuck) step ask the solver nothing,
    // since a one-step search, which does not externalise the state, asks nothing. So every
    // query of the final search is posed by the final state's result simplification, after its
    // step returned. A solver that refutes nothing leaves the final state, and the search is
    // complete.
    let unexternalised = answering();
    let _ = search_with(
        k_rust_backend::search::SearchType::One,
        &unexternalised,
        &CancellationToken::new(),
    );
    assert!(unexternalised.transcript.borrow().is_empty());
    let control_solver = answering();
    let control = search(&control_solver, &CancellationToken::new());
    let queries = control_solver.transcript.borrow().len();
    assert!(queries > 0, "the externalisation asks the solver");
    assert_eq!(control.states.len(), 1, "{control:#?}");
    assert!(control.is_complete(), "{control:#?}");

    // A cancellation raised by the solver during the last pending state's result
    // simplification is observed by that query, which answers with the stop: the constraints
    // were not decided, so no state is published, and the search ends with the stop.
    let token = CancellationToken::new();
    let solver = answering().cancelling_at(0, token.clone()).polling();
    let stopped = search(&solver, &token);
    assert!(stopped.states.is_empty(), "{stopped:#?}");
    let [
        k_rust_backend::search::IncompleteSearch::Stopped {
            state,
            cause: StopCause::Cancelled,
        },
    ] = stopped.incomplete.as_slice()
    else {
        panic!("expected cancellation, found {:#?}", stopped.incomplete);
    };
    assert_eq!(state.depth, 0);
    assert_eq!(
        stopped.end,
        k_rust_backend::search::SearchEnd::Stopped(StopCause::Cancelled)
    );

    // A cancellation raised after the step returned and after the last answer of the result's
    // simplification: every answer the state rests on arrived, so it is published, and the
    // search is complete although the request is now cancelled.
    let token = CancellationToken::new();
    let solver = answering().cancelling_at(queries - 1, token.clone());
    let published = search(&solver, &token);
    assert!(token.is_cancelled());
    assert_eq!(solver.transcript.borrow().len(), queries);
    assert_eq!(published.states, control.states, "{published:#?}");
    assert!(published.is_complete(), "{published:#?}");
}

#[test]
fn execution_disables_console_capability_after_a_symbolic_transition() {
    let definition = console_io_definition(
        r#"
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                pending{}(X:SortK{})
            ) [label{}("make-symbolic")]
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(pending{}(X:SortK{}), \top{SortK{}}()),
                write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("hidden"))
            ) [label{}("write")]
        "#,
    );

    let result = execute_with_io_state(
        &definition,
        console_pattern(&definition, "initial{}()"),
        ExecutionOptions::default(),
        ExecutionIoState::default(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one symbolic leaf: {result:#?}");
    };
    assert!(matches!(
        leaf.halt_reason,
        HaltReason::Simplification(SimplificationError::UnsupportedHook { ref hook, .. })
            if hook == "IO.write"
    ));
    assert!(leaf.io.transcript().is_empty());
}

#[test]
fn rejected_console_candidate_does_not_leak_its_transcript() {
    let definition = console_io_definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortK{}, R}(
                    dead{}(X:SortK{}),
                    \and{SortK{}}(X:SortK{}, \bottom{SortK{}}())
                )
            ) [label{}("dead"), simplification{}()]
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                dead{}(write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("rolled back")))
            ) [label{}("left")]
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                write{}(\dv{SortInt{}}("2"), \dv{SortString{}}("retained"))
            ) [label{}("right")]
        "#,
    );

    let result = execute_with_io_state(
        &definition,
        console_pattern(&definition, "initial{}()"),
        ExecutionOptions::default(),
        ExecutionIoState::default(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one retained branch: {result:#?}");
    };
    assert_eq!(leaf.io.transcript().len(), 1);
    assert_eq!(leaf.io.transcript()[0].descriptor, 2);
    assert_eq!(leaf.io.transcript()[0].bytes.as_ref(), b"retained");
}

#[test]
fn rejected_read_candidate_does_not_advance_the_retained_cursor() {
    let definition = console_io_definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortK{}, R}(
                    deadInt{}(X:SortIOInt{}),
                    \and{SortK{}}(dotk{}(), \bottom{SortK{}}())
                )
            ) [label{}("dead-int"), simplification{}()]
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                deadInt{}(getc{}(\dv{SortInt{}}("0")))
            ) [label{}("left")]
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                keepInt{}(getc{}(\dv{SortInt{}}("0")))
            ) [label{}("right")]
        "#,
    );

    let result = execute_with_io_state(
        &definition,
        console_pattern(&definition, "initial{}()"),
        ExecutionOptions::default(),
        ExecutionIoState::new(Vec::from(&b"Z"[..])),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one retained branch: {result:#?}");
    };
    assert_eq!(leaf.io.cursor(), 1);
    let TermKind::Application { arguments, .. } = leaf.pattern.term.kind() else {
        panic!("expected retained wrapper: {leaf:#?}");
    };
    assert!(matches!(
        arguments[0].kind(),
        TermKind::Injection { term, .. }
            if matches!(term.kind(), TermKind::DomainValue { value, .. } if value == "90")
    ));
}

#[test]
fn console_rewrite_branches_own_independent_transcripts() {
    let definition = console_io_definition(
        r#"
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("left"))
            ) [label{}("left")]
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                write{}(\dv{SortInt{}}("2"), \dv{SortString{}}("right"))
            ) [label{}("right")]
        "#,
    );

    let result = execute_with_io_state(
        &definition,
        console_pattern(&definition, "initial{}()"),
        ExecutionOptions::default(),
        ExecutionIoState::default(),
    );

    assert_eq!(result.leaves.len(), 2);
    assert_eq!(result.leaves[0].io.transcript()[0].bytes.as_ref(), b"left");
    assert_eq!(result.leaves[1].io.transcript()[0].bytes.as_ref(), b"right");
}

#[test]
fn console_rewrite_branches_own_independent_input_cursors() {
    let definition = console_io_definition(
        r#"
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                keepInt{}(getc{}(\dv{SortInt{}}("0")))
            ) [label{}("one")]
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                keepString{}(read{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("2")))
            ) [label{}("two")]
        "#,
    );

    let result = execute_with_io_state(
        &definition,
        console_pattern(&definition, "initial{}()"),
        ExecutionOptions::default(),
        ExecutionIoState::new(Vec::from(&b"abc"[..])),
    );

    assert_eq!(result.leaves.len(), 2);
    assert_eq!(result.leaves[0].io.cursor(), 1);
    assert_eq!(result.leaves[1].io.cursor(), 2);
}

#[test]
fn console_cut_point_keeps_candidate_output_out_of_the_parent_transcript() {
    let definition = console_io_definition(
        r#"
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("candidate"))
            ) [label{}("stop")]
        "#,
    );

    let result = execute_with_io_state(
        &definition,
        console_pattern(&definition, "initial{}()"),
        ExecutionOptions {
            cut_point_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
        ExecutionIoState::default(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one cut-point leaf: {result:#?}");
    };
    assert!(leaf.io.transcript().is_empty());
    let HaltReason::CutPointRule {
        rule, next_states, ..
    } = &leaf.halt_reason
    else {
        panic!("expected a cut-point halt: {leaf:#?}");
    };
    assert_eq!(rule, "stop");
    assert_eq!(next_states.len(), 1);
    assert_eq!(next_states[0].label.as_deref(), Some("stop"));
}

#[test]
fn stopped_console_branch_keeps_candidate_output_out_of_the_parent_transcript() {
    let definition = console_io_definition(
        r#"
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("left"))
            ) [label{}("left")]
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                write{}(\dv{SortInt{}}("2"), \dv{SortString{}}("right"))
            ) [label{}("right")]
        "#,
    );

    let result = execute_with_io_state(
        &definition,
        console_pattern(&definition, "initial{}()"),
        ExecutionOptions {
            branch_mode: ExecutionBranchMode::StopAtBranch,
            ..ExecutionOptions::default()
        },
        ExecutionIoState::default(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one stopped branch leaf: {result:#?}");
    };
    assert!(leaf.io.transcript().is_empty());
    let HaltReason::Branch { branches, .. } = &leaf.halt_reason else {
        panic!("expected a branch halt: {leaf:#?}");
    };
    assert_eq!(branches.len(), 2);
}

#[test]
fn console_terminal_rule_commits_the_selected_transition_output() {
    let definition = console_io_definition(
        r#"
            axiom{} \rewrites{SortK{}}(
                \and{SortK{}}(initial{}(), \top{SortK{}}()),
                write{}(\dv{SortInt{}}("2"), \dv{SortString{}}("terminal"))
            ) [label{}("stop")]
        "#,
    );

    let result = execute_with_io_state(
        &definition,
        console_pattern(&definition, "initial{}()"),
        ExecutionOptions {
            terminal_rules: BTreeSet::from(["stop".into()]),
            ..ExecutionOptions::default()
        },
        ExecutionIoState::default(),
    );

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one terminal leaf: {result:#?}");
    };
    assert_eq!(
        leaf.halt_reason,
        HaltReason::TerminalRule {
            rule: "stop".into(),
            open: None
        }
    );
    assert_eq!(leaf.io.transcript().len(), 1);
    assert_eq!(leaf.io.transcript()[0].hook, "IO.write");
    assert_eq!(leaf.io.transcript()[0].descriptor, 2);
    assert_eq!(leaf.io.transcript()[0].bytes.as_ref(), b"terminal");
}

/// Two rules from `initial`, each writing its argument terms' console effects while its
/// right-hand side is normalized, both ending in `pair(dotk, dotk)` (the definition has no
/// `~>`, so a sequence of writes is the arguments of one constructor).
fn console_two_writers_definition(left: &str, right: &str) -> BackendDefinition {
    console_io_definition(&format!(
        r#"
            axiom{{}} \rewrites{{SortK{{}}}}(
                \and{{SortK{{}}}}(initial{{}}(), \top{{SortK{{}}}}()),
                {left}
            ) [label{{}}("left")]
            axiom{{}} \rewrites{{SortK{{}}}}(
                \and{{SortK{{}}}}(initial{{}}(), \top{{SortK{{}}}}()),
                {right}
            ) [label{{}}("right")]
        "#
    ))
}

fn console_write(descriptor: i32, text: &str) -> String {
    format!(r#"write{{}}(\dv{{SortInt{{}}}}("{descriptor}"), \dv{{SortString{{}}}}("{text}"))"#)
}

fn console_putc(descriptor: i32, byte: u8) -> String {
    format!(r#"putc{{}}(\dv{{SortInt{{}}}}("{descriptor}"), \dv{{SortInt{{}}}}("{byte}"))"#)
}

fn execute_console_writers(
    definition: &BackendDefinition,
    result_modality: ResultModality,
) -> ExecutionResult {
    execute_with_io_state(
        definition,
        console_pattern(definition, "initial{}()"),
        ExecutionOptions {
            result_modality,
            ..ExecutionOptions::default()
        },
        ExecutionIoState::default(),
    )
}

/// The bytes each leaf wrote, as `(descriptor, bytes)` per transcript entry.
fn console_leaf_writes(result: &ExecutionResult) -> Vec<Vec<(i32, Vec<u8>)>> {
    result
        .leaves
        .iter()
        .map(|leaf| {
            leaf.io
                .transcript()
                .iter()
                .map(|entry| (entry.descriptor, entry.bytes.to_vec()))
                .collect()
        })
        .collect()
}

// A process observes a console as the input consumed and the byte streams written in order;
// which hook wrote the bytes and how they were split into calls is not part of it, so the two
// paths end in one state.
#[test]
fn state_set_merges_leaves_whose_console_writes_the_same_bytes_by_different_hooks() {
    let definition = console_two_writers_definition(
        &format!("pair{{}}({}, dotk{{}}())", console_write(1, "ab")),
        &format!("pair{{}}({}, {})", console_putc(1, 97), console_putc(1, 98)),
    );

    let result = execute_console_writers(&definition, ResultModality::StateSet);

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one merged leaf: {result:#?}");
    };
    assert_eq!(leaf.halt_reason, HaltReason::Stuck);
    assert_eq!(
        leaf.pattern,
        console_pattern(&definition, "pair{}(dotk{}(), dotk{}())")
    );
    let written = leaf
        .io
        .transcript()
        .iter()
        .flat_map(|entry| {
            assert_eq!(entry.descriptor, 1);
            entry.bytes.iter().copied()
        })
        .collect::<Vec<_>>();
    assert_eq!(written, b"ab");
}

#[test]
fn state_set_merges_leaves_that_differ_only_by_an_empty_write() {
    let definition = console_two_writers_definition(
        &format!("pair{{}}({}, dotk{{}}())", console_write(1, "ab")),
        &format!(
            "pair{{}}({}, {})",
            console_write(1, "ab"),
            console_write(2, "")
        ),
    );

    let result = execute_console_writers(&definition, ResultModality::StateSet);

    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one merged leaf: {result:#?}");
    };
    assert_eq!(
        leaf.pattern,
        console_pattern(&definition, "pair{}(dotk{}(), dotk{}())")
    );
}

// The interleaving of descriptors is observable (both streams may be one terminal), so writes
// to different descriptors in a different order are different consoles.
#[test]
fn state_set_keeps_leaves_whose_interleaving_differs() {
    let definition = console_two_writers_definition(
        &format!(
            "pair{{}}({}, {})",
            console_write(1, "a"),
            console_write(2, "b")
        ),
        &format!(
            "pair{{}}({}, {})",
            console_write(2, "b"),
            console_write(1, "a")
        ),
    );

    let result = execute_console_writers(&definition, ResultModality::StateSet);

    assert_eq!(
        console_leaf_writes(&result),
        [
            vec![(1, b"a".to_vec()), (2, b"b".to_vec())],
            vec![(2, b"b".to_vec()), (1, b"a".to_vec())],
        ],
        "{result:#?}"
    );
}

#[test]
fn path_set_keeps_leaves_whose_console_writes_the_same_bytes_by_different_hooks() {
    let definition = console_two_writers_definition(
        &format!("pair{{}}({}, dotk{{}}())", console_write(1, "ab")),
        &format!("pair{{}}({}, {})", console_putc(1, 97), console_putc(1, 98)),
    );

    let result = execute_console_writers(&definition, ResultModality::PathSet);

    assert_eq!(result.modality, ResultModality::PathSet);
    assert_eq!(
        console_leaf_writes(&result),
        [
            vec![(1, b"ab".to_vec())],
            vec![(1, b"a".to_vec()), (1, b"b".to_vec())],
        ],
        "{result:#?}"
    );
}

#[test]
fn breadth_bound_returns_the_live_execution_frontier() {
    let definition = unconditional_branch_definition();

    let result = execute(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions {
            max_breadth: Some(1),
            ..ExecutionOptions::default()
        },
    );

    assert_eq!(result.leaves.len(), 2);
    assert!(
        result
            .leaves
            .iter()
            .all(|leaf| leaf.depth == 1 && leaf.halt_reason == HaltReason::BreadthBound)
    );
    assert_eq!(
        result
            .leaves
            .iter()
            .map(|leaf| match written_value(&leaf.pattern.term) {
                Some(value) => value,
                None => panic!("expected a domain value, found {:?}", leaf.pattern.term),
            })
            .collect::<Vec<_>>(),
        vec!["left", "right"]
    );
}

#[test]
fn breadth_bound_keeps_leaves_finished_before_the_frontier_exceeds_the_bound() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("start")), \top{SortC{}}()),
                done{}(\dv{SortS{}}("s1"))
            ) [label{}("start-s1")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("start")), \top{SortC{}}()),
                wrap{}(\dv{SortS{}}("s2"))
            ) [label{}("start-s2")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("s2")), \top{SortC{}}()),
                done{}(\dv{SortS{}}("x"))
            ) [label{}("s2-x")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("s2")), \top{SortC{}}()),
                done{}(\dv{SortS{}}("y"))
            ) [label{}("s2-y")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(wrap{}(\dv{SortS{}}("s2")), \top{SortC{}}()),
                done{}(\dv{SortS{}}("z"))
            ) [label{}("s2-z")]
            "#,
    );

    let result = execute(
        &definition,
        subject(&definition, "start"),
        ExecutionOptions {
            max_breadth: Some(2),
            ..ExecutionOptions::default()
        },
    );

    assert_eq!(result.leaves.len(), 4, "{result:?}");
    for (leaf, (value, reason, depth)) in result.leaves.iter().zip([
        ("s1", HaltReason::Stuck, 1),
        ("x", HaltReason::BreadthBound, 2),
        ("y", HaltReason::BreadthBound, 2),
        ("z", HaltReason::BreadthBound, 2),
    ]) {
        assert_eq!(
            leaf.pattern.term,
            internal_term(
                &definition,
                &format!(r#"done{{}}(\dv{{SortS{{}}}}("{value}"))"#)
            )
        );
        assert_eq!(leaf.halt_reason, reason);
        assert_eq!(leaf.depth, depth);
    }
}

#[test]
fn explore_all_covers_the_distinct_final_states_of_generated_reachability_graphs() {
    for levels in 1..=4 {
        // Each diamond has two routes to its successor and one stuck side node. This table is
        // also the oracle's graph; the oracle never asks the backend which states it explored.
        let mut rules: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for level in 0..levels {
            let start = format!("start-{level}");
            let left = format!("left-{level}");
            let right = format!("right-{level}");
            let next = format!("start-{}", level + 1);
            let side = format!("side-{level}");
            rules.insert(start, vec![left.clone(), right.clone()]);
            rules.insert(left, vec![next.clone(), side.clone()]);
            rules.insert(right, vec![next, side]);
        }

        let mut axioms = String::new();
        for (from, destinations) in &rules {
            for (edge, to) in destinations.iter().enumerate() {
                write!(
                    axioms,
                    r#"axiom{{}} \rewrites{{SortC{{}}}}(
                        \and{{SortC{{}}}}(wrap{{}}(\dv{{SortS{{}}}}("{from}")), \top{{SortC{{}}}}()),
                        wrap{{}}(\dv{{SortS{{}}}}("{to}"))
                    ) [label{{}}("{from}-{edge}")]
                    "#
                )
                .unwrap();
            }
        }
        let definition = definition(&axioms);

        // Every root-to-leaf path of the rule table, as (node, halted at the depth bound, labels).
        // The worklist has no visited set, so a node reached by several routes is one entry per
        // route.
        let expected_paths = |max_depth: Option<usize>| {
            let mut pending = VecDeque::from([(String::from("start-0"), Vec::<String>::new())]);
            let mut paths = BTreeSet::new();
            while let Some((node, labels)) = pending.pop_front() {
                if max_depth.is_some_and(|limit| labels.len() == limit) {
                    assert!(paths.insert((node, true, labels)), "paths are distinct");
                } else if let Some(destinations) = rules.get(&node) {
                    for (edge, next) in destinations.iter().enumerate() {
                        let mut labels = labels.clone();
                        labels.push(format!("{node}-{edge}"));
                        pending.push_back((next.clone(), labels));
                    }
                } else {
                    assert!(paths.insert((node, false, labels)), "paths are distinct");
                }
            }
            paths
        };

        for max_depth in [None, Some(2 * levels - 1)] {
            let paths = expected_paths(max_depth);
            let expected_states = paths
                .iter()
                .map(|(node, bounded, _)| (node.clone(), *bounded))
                .collect::<BTreeSet<_>>();
            let mut state_set_configurations = Vec::new();
            for result_modality in [ResultModality::StateSet, ResultModality::PathSet] {
                let options = ExecutionOptions {
                    max_depth: max_depth.map_or(u64::MAX, |depth| depth as u64),
                    result_modality,
                    ..ExecutionOptions::default()
                };
                let result = execute(&definition, subject(&definition, "start-0"), options);
                assert_eq!(result.modality, result_modality);
                let mut actual_states = BTreeSet::new();
                let mut actual_paths = BTreeSet::new();
                for leaf in &result.leaves {
                    let node = match leaf.pattern.term.kind() {
                        TermKind::Application { arguments, .. } => match arguments[0].kind() {
                            TermKind::DomainValue { value, .. } => {
                                value.as_utf8().unwrap().to_owned()
                            }
                            other => panic!("expected a domain value, found {other:?}"),
                        },
                        other => panic!("expected a wrapped node, found {other:?}"),
                    };
                    assert_eq!(leaf.pattern, subject(&definition, &node));
                    let bounded = match leaf.halt_reason {
                        HaltReason::Stuck => false,
                        HaltReason::DepthBound { open: None } => true,
                        ref other => panic!("unexpected halt reason: {other:?}"),
                    };
                    let labels = leaf
                        .trace
                        .iter()
                        .map(|entry| entry.label.clone().unwrap())
                        .collect::<Vec<_>>();
                    if result_modality == ResultModality::StateSet {
                        assert!(
                            actual_states.insert((node.clone(), bounded)),
                            "duplicate state-set leaf"
                        );
                    } else {
                        actual_states.insert((node.clone(), bounded));
                    }
                    assert!(
                        actual_paths.insert((node, bounded, labels)),
                        "two leaves share a path"
                    );
                }
                let context = format!(
                    "levels={levels}, max_depth={max_depth:?}, modality={result_modality:?}"
                );
                assert_eq!(actual_states, expected_states, "{context}");
                match result_modality {
                    // Each state-set leaf is the first path in depth-first order to its state.
                    ResultModality::StateSet => {
                        assert!(actual_paths.is_subset(&paths), "{context}");
                        state_set_configurations = result
                            .leaves
                            .iter()
                            .map(|leaf| leaf.pattern.clone())
                            .collect::<Vec<_>>();
                    }
                    // One leaf per explored path, and the deduplicated configurations are the
                    // state-set result's.
                    ResultModality::PathSet => {
                        assert_eq!(result.leaves.len(), paths.len(), "{context}");
                        assert_eq!(actual_paths, paths, "{context}");
                        let mut deduplicated = Vec::new();
                        for leaf in &result.leaves {
                            if !deduplicated.contains(&leaf.pattern) {
                                deduplicated.push(leaf.pattern.clone());
                            }
                        }
                        assert_eq!(deduplicated, state_set_configurations, "{context}");
                    }
                }
            }
        }
    }
}

#[test]
fn zero_breadth_returns_the_initial_configuration() {
    let definition = unconditional_branch_definition();
    let initial = subject(&definition, "value");

    let result = execute(
        &definition,
        initial.clone(),
        ExecutionOptions {
            max_breadth: Some(0),
            ..ExecutionOptions::default()
        },
    );

    assert_eq!(result.leaves.len(), 1);
    assert_eq!(result.leaves[0].pattern, initial);
    assert_eq!(result.leaves[0].halt_reason, HaltReason::BreadthBound);
}

#[test]
fn any_mode_uses_the_first_applicable_rule() {
    let definition = unconditional_branch_definition();

    let result = execute(
        &definition,
        subject(&definition, "value"),
        ExecutionOptions {
            mode: ExecutionMode::Any,
            ..ExecutionOptions::default()
        },
    );

    // Equal priority: the first applicable rule in declaration order wins.
    assert_eq!(result.leaves.len(), 1);
    assert_eq!(result.leaves[0].depth, 1);
    assert_eq!(written_value(&result.leaves[0].pattern.term), Some("left"));
    assert_eq!(result.leaves[0].trace[0].label.as_deref(), Some("left"));
}

#[cfg(feature = "z3")]
#[test]
fn any_mode_passes_only_the_first_rules_remainder_to_later_rules() {
    let definition = definition(
        r#"
            symbol fallback{}(SortS{}) : SortS{}
                [function{}(), total{}(), injective{}(), no-evaluators{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(\dv{SortS{}}("a")),
                    \top{SortC{}}()
                ),
                done{}(\dv{SortS{}}("first"))
            ) [label{}("specific")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(fallback{}(X:SortS{})),
                    \top{SortC{}}()
                ),
                done{}(fallback{}(X:SortS{}))
            ) [label{}("fallback")]
            "#,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let result = execute_with_solver(
        &definition,
        Pattern {
            term: internal_term(&definition, "wrap{}(Y:SortS{})"),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            mode: ExecutionMode::Any,
            max_depth: 1,
            ..ExecutionOptions::default()
        },
        &solver,
    );

    assert_eq!(result.leaves.len(), 3);
    let specific = result
        .leaves
        .iter()
        .find(|leaf| written_value(&leaf.pattern.term) == Some("first"))
        .expect("the first rule should own its matching branch");
    let fallback = result
        .leaves
        .iter()
        .find(|leaf| {
            matches!(
                leaf.pattern.term.kind(),
                TermKind::Application { symbol, arguments, .. }
                    if symbol.name.as_ref() == "done"
                        && matches!(
                            arguments[0].kind(),
                            TermKind::Application { symbol, .. }
                                if symbol.name.as_ref() == "fallback"
                        )
            )
        })
        .expect("the later rule should receive the first rule's remainder");
    let uncovered = result
        .leaves
        .iter()
        .find(|leaf| leaf.pattern.term == internal_term(&definition, "wrap{}(Y:SortS{})"))
        .expect("the complement of both partial rules should remain visible");
    assert!(!specific.pattern.constraints.is_empty());
    assert!(
        fallback
            .pattern
            .constraints
            .iter()
            .any(|predicate| matches!(predicate, Predicate::Not(_)))
    );
    assert_eq!(
        uncovered
            .pattern
            .constraints
            .iter()
            .filter(|predicate| matches!(predicate, Predicate::Not(_)))
            .count(),
        2
    );
}

#[cfg(feature = "z3")]
#[test]
fn sequential_remainders_retain_the_initial_antecedent() {
    // Rules are tried in declaration order: `second` (X = 1 or 2) covers half of the
    // antecedent Y = 0 or 1 and leaves the Y = 0 remainder to `first`. Declared the other
    // way round, `first` covers the whole antecedent and no remainder is ever formed.
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \or{SortC{}}(
                        \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("1")),
                        \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("2")),
                        \bottom{SortC{}}()
                    )
                ),
                done{}(\dv{SortS{}}("second"))
            ) [label{}("second")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \or{SortC{}}(
                        \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("0")),
                        \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("1")),
                        \bottom{SortC{}}()
                    )
                ),
                done{}(\dv{SortS{}}("first"))
            ) [label{}("first")]
            "#,
    );
    let variable = Term::variable(Variable::new("Y", Sort::simple("SortS")));
    let initial_antecedent = Predicate::Or(
        vec![
            Predicate::Equals(
                variable.clone(),
                Term::raw_domain_value(Sort::simple("SortS"), "0"),
            ),
            Predicate::Equals(variable, Term::raw_domain_value(Sort::simple("SortS"), "1")),
        ]
        .into(),
    );
    let initial = Pattern {
        term: internal_term(&definition, "wrap{}(Y:SortS{})"),
        constraints: vec![initial_antecedent.clone()],
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder,
        ..
    } = rewrite_step_sequential_with_solver(&definition, &initial, &mut fresh, &solver)
    else {
        panic!("the two partial rules must expose both successors");
    };

    assert_eq!(branches.len(), 2);
    assert!(branches.iter().all(|branch| {
        branch.before.constraints.contains(&initial_antecedent)
            && branch.pattern.constraints.contains(&initial_antecedent)
    }));
    assert!(
        remainder.is_none(),
        "nothing outside the antecedent is live"
    );
}

#[test]
fn matching_injective_function_heads_is_indeterminate_in_rewriting() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(injectiveFunction{}(X:SortS{})),
                    \top{SortC{}}()
                ),
                wrap{}(X:SortS{})
            ) [label{}("injective-match")]
            "#,
    );
    let value = r#"\dv{SortS{}}("value")"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!("wrap{{}}(injectiveFunction{{}}({value}))"),
        ),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    // t493 unique-output: a declared function's injective licenses no decomposition, so
    // `injectiveFunction(X)` against `injectiveFunction("value")` is not reduced to the only
    // binding `X = "value"`. a8 option 3: that binding is an instance of the rule all the same,
    // so the step takes it to `wrap("value")`; other arguments with the same value may match too,
    // so beside it an `Incomplete` remainder withholds the completeness of the step, naming the
    // head's injectivity as the missing fact.
    let result = rewrite_step(&definition, &subject, &mut fresh);
    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = &result
    else {
        panic!("the step applies by one instance beside an open alternative: {result:?}");
    };
    let [applied] = branches.as_slice() else {
        panic!("one candidate: {result:?}");
    };
    assert_eq!(applied.unique_id, "injective-match");
    assert_eq!(
        applied.pattern.term,
        internal_term(&definition, &format!("wrap{{}}({value})"))
    );
    assert_eq!(remainder.pattern, subject);
    assert!(
        matches!(
            &remainder.indeterminate,
            Some(UndecidedStep::Incomplete(IndeterminateReason::UnstatedFact {
                rule_id,
                fact: MissingFact::Injectivity(head),
            })) if rule_id == "injective-match" && head.to_string() == "injectiveFunction"
        ),
        "{result:?}"
    );
}

/// The rule `overloadState(upper(X)) => overloadResult(X)` at
/// `overloadState(inj(lower(token("value"))))`: the match lifts `inj(lower(..))` to
/// `upper(inj(..))` and decomposes the two applications of `upper`, binding `X`, which the right
/// side reads. The rule applies by that binding in every reading; that `X = inj(token("value"))`
/// is the only binding, and so the step's successor the only one, is `upper`'s injectivity. No
/// written sentence states `upper` one way (form F3): the written step
/// `upper(inj(Y)) = inj(lower(Y))` is an equation and states no injectivity, and `upper`'s
/// `injective{}()` states nothing at a symbol heading an equation (kk:t493's default). So the
/// decomposition rests on kk:t407-overload-uncovered's injectivity at uncovered arguments: the
/// step is not decided outside every reading scope, and a default-mode step records
/// overload-uncovered-arguments#overload-equal (k-rust-a8's ruling OVLCLEAN-3 of 2026-12-04,
/// replacing the half of Q48 (a) under which the written step decided it reading nothing; this
/// is the value pinned before Q48).
/// `upper` is declared [`KOMPILED_UPPER`]; declared a constructor it is equated and takes no step
/// ([`an_equated_constructor_greater_takes_no_overload_step`]).
#[test]
fn rewrites_through_a_direct_symbol_overload() {
    use k_rust_backend::open_point::{ReadingMode, ReadingScope};
    let definition = overload_rewrite_definition(KOMPILED_UPPER);
    let value = r#"token{}(\dv{SortToken{}}("value"))"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!("overloadState{{}}(inj{{SortSub{{}}, SortTop{{}}}}(lower{{}}({value})))"),
        ),
        constraints: Vec::new(),
    };
    let successor = internal_term(
        &definition,
        &format!("overloadResult{{}}(inj{{SortSub{{}}, SortTop{{}}}}({value}))"),
    );
    let mut fresh = FreshCounter::default();

    let unscoped = rewrite_step(&definition, &subject, &mut fresh);
    assert!(
        !matches!(unscoped, RewriteResult::Finished(_)),
        "no written sentence decides the binding outside every scope: {unscoped:?}"
    );

    let scope = ReadingScope::enter(ReadingMode::Default);
    let RewriteResult::Finished(applied) = rewrite_step(&definition, &subject, &mut fresh) else {
        panic!("directly overloaded constructors should match during rewriting");
    };
    assert!(
        scope.readings().iter().any(|reading| {
            reading.parameter == "overload-uncovered-arguments"
                && reading.reading == "overload-equal"
        }),
        "{:?}",
        scope.readings()
    );
    drop(scope);
    assert_eq!(applied.pattern.term, successor);
    assert!(applied.pattern.constraints.is_empty());
}

/// [`rewrites_through_a_direct_symbol_overload`] with `upper` declared a constructor: it heads
/// its overload axiom, so it is equated (a8's left-side test counts overload axioms) and no free
/// constructor (rel53's `constructors-unless-equated`). No lift ends at it, so even a
/// default-mode step does not apply the rule.
///
/// Only that is pinned. The step is at present stuck, refuting the overloaded root `upper`
/// against the rigid `inj` under overload-uncovered-arguments' `overload-equal`, though the
/// subject is at arguments `lower` covers, where the overload axiom makes it
/// `upper(inj(token("value")))`. kompile never writes this shape (an overload-greater
/// production is no constructor), so the refutation reaches no kompiled definition.
#[test]
fn an_equated_constructor_greater_takes_no_overload_step() {
    use k_rust_backend::open_point::{ReadingMode, ReadingScope};
    let definition = overload_rewrite_definition(CONSTRUCTOR_UPPER);
    let subject = Pattern {
        term: internal_term(
            &definition,
            r#"overloadState{}(inj{SortSub{}, SortTop{}}(lower{}(token{}(\dv{SortToken{}}("value")))))"#,
        ),
        constraints: Vec::new(),
    };
    let _scope = ReadingScope::enter(ReadingMode::Default);
    let result = rewrite_step(&definition, &subject, &mut FreshCounter::default());
    assert!(!matches!(result, RewriteResult::Finished(_)), "{result:?}");
}

#[cfg(feature = "z3")]
#[test]
fn narrows_an_injected_variable_to_a_lesser_overload() {
    let definition = overload_rewrite_definition(KOMPILED_UPPER);
    let subject = Pattern {
        term: internal_term(
            &definition,
            "overloadState{}(inj{SortSub{}, SortTop{}}(CONFIG:SortSub{}))",
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("overload narrowing should retain applied and complementary branches");
    };
    let [branch] = branches.as_slice() else {
        panic!("expected one overload narrowing branch, found {branches:?}");
    };
    let TermKind::Application { arguments, .. } = branch.pattern.term.kind() else {
        panic!("expected the overload result constructor");
    };
    let TermKind::Injection { term: result, .. } = arguments[0].kind() else {
        panic!("the narrowed argument should remain injected to SortTop");
    };
    let TermKind::Variable(fresh_variable) = result.kind() else {
        panic!("the lesser overload argument should be fresh");
    };
    assert!(fresh_variable.name.starts_with("Ex#Overload0"));
    let [Predicate::Equals(configuration, value)] = branch.pattern.constraints.as_slice() else {
        panic!("expected the overload narrowing equality");
    };
    assert!(matches!(
        configuration.kind(),
        TermKind::Variable(variable) if variable.name.as_ref() == "CONFIG"
    ));
    assert!(matches!(
        value.kind(),
        TermKind::Application { symbol, arguments, .. }
            if symbol.name.as_ref() == "lower"
                && matches!(arguments[0].kind(), TermKind::Variable(variable) if variable == fresh_variable)
    ));
    let [Predicate::Not(remainder_condition)] = remainder.pattern.constraints.as_slice() else {
        panic!("expected a negated complementary condition");
    };
    assert!(matches!(
        remainder_condition.as_ref(),
        Predicate::Exists(variable, equality)
            if variable == fresh_variable
                && equality.as_ref() == &branch.pattern.constraints[0]
    ));
}

#[test]
fn unifies_kequal_operands_when_matching_true() {
    let definition = kequal_rewrite_definition("state{}(equal{}(VALUE:SortValue{}, chosen{}()))");
    let subject = Pattern {
        term: internal_term(&definition, r#"state{}(\dv{SortBool{}}("true"))"#),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();
    // Unifying with `chosen()`, a constructor written with its F1 sentence, uses its one value,
    // kk:t400's `one-value` (ruling a8 (1)), which work outside every run withholds; the K
    // equality, not that count, is this test's subject.
    let _run = crate::support::default_run();

    let RewriteResult::Finished(applied) = rewrite_step(&definition, &subject, &mut fresh) else {
        panic!("true K equality should unify its operands");
    };
    assert_eq!(applied.pattern.term, internal_term(&definition, "done{}()"));
    assert!(applied.pattern.constraints.is_empty());
    assert!(applied.substitution.iter().any(|(variable, value)| {
        variable.name.ends_with("VALUE") && value == &internal_term(&definition, "chosen{}()")
    }));
}

#[test]
fn unifies_integer_equality_operands_when_matching_true() {
    let definition = scalar_equality_rewrite_definition("INT.eq", "SortInt", "INT.Int");
    let subject = Pattern {
        term: internal_term(&definition, r#"state{}(\dv{SortBool{}}("true"))"#),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Finished(applied) = rewrite_step(&definition, &subject, &mut fresh) else {
        panic!("true integer equality should unify its operands");
    };
    assert!(applied.substitution.iter().any(|(variable, value)| {
        variable.name.ends_with("VALUE") && value == &internal_term(&definition, "value{}()")
    }));
}

#[test]
fn unifies_string_equality_operands_when_matching_true() {
    let definition = scalar_equality_rewrite_definition("STRING.eq", "SortString", "STRING.String");
    let subject = Pattern {
        term: internal_term(&definition, r#"state{}(\dv{SortBool{}}("true"))"#),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Finished(applied) = rewrite_step(&definition, &subject, &mut fresh) else {
        panic!("true string equality should unify its operands");
    };
    assert!(applied.substitution.iter().any(|(variable, value)| {
        variable.name.ends_with("VALUE") && value == &internal_term(&definition, "value{}()")
    }));
}

#[test]
fn unifies_both_conjunction_operands_when_matching_true() {
    let definition =
        boolean_rewrite_definition("state{}(and{}(LEFT:SortBool{}, RIGHT:SortBool{}))");
    let subject = Pattern {
        term: internal_term(&definition, r#"state{}(\dv{SortBool{}}("true"))"#),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Finished(applied) = rewrite_step(&definition, &subject, &mut fresh) else {
        panic!("true conjunction should bind both operands to true");
    };
    assert_eq!(applied.substitution.len(), 2);
    assert!(applied.substitution.iter().all(|(variable, value)| {
        (variable.name.ends_with("LEFT") || variable.name.ends_with("RIGHT"))
            && value == &Term::raw_domain_value(Sort::simple("SortBool"), "true")
    }));
}

#[test]
fn unifies_both_disjunction_operands_when_matching_false() {
    let definition = boolean_rewrite_definition("state{}(or{}(LEFT:SortBool{}, RIGHT:SortBool{}))");
    let subject = Pattern {
        term: internal_term(&definition, r#"state{}(\dv{SortBool{}}("false"))"#),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Finished(applied) = rewrite_step(&definition, &subject, &mut fresh) else {
        panic!("false disjunction should bind both operands to false");
    };
    assert_eq!(applied.substitution.len(), 2);
    assert!(applied.substitution.iter().all(|(variable, value)| {
        (variable.name.ends_with("LEFT") || variable.name.ends_with("RIGHT"))
            && value == &Term::raw_domain_value(Sort::simple("SortBool"), "false")
    }));
}

#[test]
fn unifies_negation_operand_with_the_opposite_boolean() {
    let definition = boolean_rewrite_definition("state{}(not{}(VALUE:SortBool{}))");
    let subject = Pattern {
        term: internal_term(&definition, r#"state{}(\dv{SortBool{}}("true"))"#),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Finished(applied) = rewrite_step(&definition, &subject, &mut fresh) else {
        panic!("negation should bind its operand to the opposite Boolean");
    };
    assert!(applied.substitution.iter().any(|(variable, value)| {
        variable.name.ends_with("VALUE")
            && value == &Term::raw_domain_value(Sort::simple("SortBool"), "false")
    }));
}

#[cfg(feature = "z3")]
#[test]
fn constrains_configuration_conjunction_operands_when_matching_true() {
    let definition = boolean_rewrite_definition(r#"state{}(\dv{SortBool{}}("true"))"#);
    let subject = Pattern {
        term: internal_term(
            &definition,
            "state{}(and{}(LEFT:SortBool{}, RIGHT:SortBool{}))",
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("configuration conjunction should retain its complementary state");
    };
    let [branch] = branches.as_slice() else {
        panic!("expected one conjunction branch, found {branches:?}");
    };
    let expected = ["LEFT", "RIGHT"]
        .map(|name| Predicate::Term(internal_term(&definition, &format!("{name}:SortBool{{}}"))))
        .to_vec();
    assert_eq!(branch.pattern.constraints, expected);
    assert_eq!(
        remainder.pattern.constraints,
        [Predicate::Not(Arc::new(Predicate::And(expected.into())))]
    );
}

#[cfg(feature = "z3")]
#[test]
fn negates_kequal_operand_unification_when_matching_false() {
    let definition = kequal_rewrite_definition(
        "stateWithContext{}(equal{}(VALUE:SortValue{}, chosen{}()), CONTEXT:SortValue{})",
    );
    let subject = Pattern {
        term: internal_term(
            &definition,
            r#"stateWithContext{}(\dv{SortBool{}}("false"), SYMBOLIC:SortValue{})"#,
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();
    // As in `unifies_kequal_operands_when_matching_true`: `chosen()`'s one value is t400's
    // `one-value`, not this test's subject, so the step runs in a default-mode scope.
    let _run = crate::support::default_run();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("false K equality should retain disequality and complementary branches");
    };
    let [branch] = branches.as_slice() else {
        panic!("expected one disequality branch, found {branches:?}");
    };
    let [disequality @ Predicate::Not(inner)] = branch.pattern.constraints.as_slice() else {
        panic!("expected the negated operand equality");
    };
    let Predicate::Equals(left, right) = inner.as_ref() else {
        panic!("expected an equality beneath the negation");
    };
    let TermKind::Variable(fresh_variable) = left.kind() else {
        panic!("the unbound equality operand should be freshened");
    };
    assert!(fresh_variable.name.starts_with("Ex#VALUE"));
    assert_eq!(right, &internal_term(&definition, "chosen{}()"));
    assert!(matches!(
        remainder.pattern.constraints.as_slice(),
        [Predicate::Not(complement)]
            if matches!(complement.as_ref(), Predicate::Exists(variable, condition)
                if variable == fresh_variable && condition.as_ref() == disequality)
    ));
}

#[cfg(feature = "z3")]
#[test]
fn constrains_configuration_kequal_operands_when_matching_true() {
    let definition = kequal_rewrite_definition(r#"state{}(\dv{SortBool{}}("true"))"#);
    let subject = Pattern {
        term: internal_term(
            &definition,
            "state{}(equal{}(CONFIG:SortValue{}, chosen{}()))",
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();
    // As in `unifies_kequal_operands_when_matching_true`: `chosen()`'s one value is t400's
    // `one-value`, not this test's subject, so the step runs in a default-mode scope.
    let _run = crate::support::default_run();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("configuration equality should retain applied and complementary branches");
    };
    let [branch] = branches.as_slice() else {
        panic!("expected one configuration equality branch, found {branches:?}");
    };
    let condition = Predicate::Equals(
        internal_term(&definition, "CONFIG:SortValue{}"),
        internal_term(&definition, "chosen{}()"),
    );
    assert_eq!(
        branch.pattern.constraints.as_slice(),
        std::slice::from_ref(&condition)
    );
    assert_eq!(
        remainder.pattern.constraints,
        [Predicate::Not(Arc::new(condition))]
    );
}

#[cfg(feature = "z3")]
#[test]
fn splits_symbolic_if_then_else_during_rewrite_matching() {
    let definition = ite_rewrite_definition("state{}(chosen{}())");
    let subject = Pattern {
        term: internal_term(
            &definition,
            "state{}(ite{}(CONDITION:SortBool{}, chosen{}(), rejected{}()))",
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("one viable ITE branch should retain its complementary state");
    };
    let [branch] = branches.as_slice() else {
        panic!("only the selected constructor should match, found {branches:?}");
    };
    assert_eq!(branch.pattern.term, internal_term(&definition, "done{}()"));
    let selected = Predicate::Term(internal_term(&definition, "CONDITION:SortBool{}"));
    assert_eq!(
        branch.pattern.constraints.as_slice(),
        std::slice::from_ref(&selected)
    );
    assert_eq!(
        remainder.pattern.constraints,
        [Predicate::Not(Arc::new(selected))]
    );
}

#[cfg(feature = "z3")]
#[test]
fn splits_symbolic_if_then_else_on_the_rule_side() {
    let definition =
        ite_rewrite_definition("state{}(ite{}(CONDITION:SortBool{}, chosen{}(), rejected{}()))");
    let subject = Pattern {
        term: internal_term(&definition, "state{}(chosen{}())"),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Finished(applied) =
        rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("the viable rule-side ITE branch should match exhaustively");
    };
    assert_eq!(applied.pattern.term, internal_term(&definition, "done{}()"));
    assert!(applied.pattern.constraints.is_empty());
    assert!(applied.substitution.iter().any(|(variable, value)| {
        variable.name.ends_with("CONDITION")
            && value == &Term::raw_domain_value(Sort::simple("SortBool"), "true")
    }));
}

#[cfg(feature = "z3")]
#[test]
fn recursively_splits_nested_symbolic_if_then_else() {
    let definition = ite_rewrite_definition("state{}(chosen{}())");
    let subject = Pattern {
        term: internal_term(
            &definition,
            "state{}(ite{}(OUTER:SortBool{}, ite{}(INNER:SortBool{}, chosen{}(), rejected{}()), rejected{}()))",
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("the nested viable path should retain its complementary state");
    };
    let [branch] = branches.as_slice() else {
        panic!("only one nested ITE path should match, found {branches:?}");
    };
    let expected = ["OUTER", "INNER"]
        .map(|name| Predicate::Term(internal_term(&definition, &format!("{name}:SortBool{{}}"))))
        .to_vec();
    assert_eq!(branch.pattern.constraints, expected);
    assert_eq!(
        remainder.pattern.constraints,
        [Predicate::Not(Arc::new(Predicate::And(expected.into())))]
    );
}

/// `step` run in a default-mode scope, which takes the reading `hook-carries` of
/// hook-at-declared-sort, asserting that it took that reading and no other. A fixture's Set sort
/// whose element is declared at a sort other than `KItem`, or a cell collection's, is no library
/// Set: a set match there that pairs a pattern element and a frame with the subject's elements,
/// cancels common parts, or refutes by item counts reads the elements as distinct, which is
/// that reading (`matching::elements_read_distinct`); under `dedup` a frame may hold an element
/// the pattern matched again. Taking no reading, such a match is undecided.
fn taking_hook_carries<T>(step: impl FnOnce() -> T) -> T {
    taking_readings(&[HOOK_CARRIES], step)
}

/// `step` run in a default-mode scope, asserting that it took exactly `readings`.
fn taking_readings<T>(
    readings: &[k_rust_backend::open_point::ParameterReading],
    step: impl FnOnce() -> T,
) -> T {
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    let result = step();
    assert_eq!(scope.readings(), readings);
    result
}

/// [`taking_hook_carries`] where the step also unifies the heating pattern's `heat(HOLE, K1)`
/// with a subject's `heat(..)` of constructor arguments, at the cell-set fixture's plain `heat`
/// (`[anywhere{}(), injective{}()]`, one value by its written functional sentence): no equation
/// of the fixture has `heat`'s application as its left side (its functional sentence is a stated
/// fact, and its rule a rewrite), so kk:t493's default `injectivity-unless-equated` states
/// `heat`'s no confusion with itself, and the step's unification takes it there (matching reads
/// no injectivity from the attribute). Binding `HOLE` and `K1` each to one constructor argument
/// is a lone binding, which asks nothing of kk:t400 (ruling a8, 9d76ec19cb).
fn taking_hook_carries_and_heat_injectivity<T>(step: impl FnOnce() -> T) -> T {
    taking_readings(&[HOOK_CARRIES, INJECTIVITY_UNLESS_EQUATED], step)
}

#[test]
fn branches_for_every_concrete_set_element_selection() {
    let definition = set_selection_definition();
    let first = r#"\dv{SortElement{}}("first")"#;
    let second = r#"\dv{SortElement{}}("second")"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!("state{{}}(setConcat{{}}(setItem{{}}({first}), setItem{{}}({second})))"),
        ),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: None,
        ..
    } = taking_hook_carries(|| rewrite_step(&definition, &subject, &mut fresh))
    else {
        panic!("set selection should produce one exhaustive branch per element");
    };
    let mut actual = branches
        .iter()
        .map(|branch| branch.pattern.term.clone())
        .collect::<Vec<_>>();
    actual.sort();
    let mut expected = vec![
        internal_term(
            &definition,
            &format!("picked{{}}({first}, setItem{{}}({second}))"),
        ),
        internal_term(
            &definition,
            &format!("picked{{}}({second}, setItem{{}}({first}))"),
        ),
    ];
    expected.sort();

    assert_eq!(actual, expected);
    assert!(
        branches
            .iter()
            .all(|branch| branch.pattern.constraints.is_empty())
    );
}

#[cfg(feature = "z3")]
#[test]
fn narrows_a_closed_set_pattern_into_an_empty_subject_frame() {
    let definition = closed_collection_frame_definition();
    let subject = Pattern {
        term: internal_term(
            &definition,
            r#"setState{}(setConcat{}(setItem{}(\dv{SortElement{}}("first")), FRAME:SortSet{}))"#,
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = taking_hook_carries(|| {
        rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    })
    else {
        panic!("closed Set matching should produce applied and complementary branches");
    };
    let [branch] = branches.as_slice() else {
        panic!("the empty-frame assignment should be unique: {branches:?}");
    };
    let frame_is_empty = Predicate::Equals(
        internal_term(&definition, "FRAME:SortSet{}"),
        internal_term(&definition, "setUnit{}()"),
    );

    assert_eq!(
        branch.pattern.term,
        internal_term(&definition, "setDone{}()")
    );
    assert_eq!(
        branch.pattern.constraints.as_slice(),
        std::slice::from_ref(&frame_is_empty)
    );
    assert_eq!(remainder.pattern.term, subject.term);
    assert_eq!(
        remainder.pattern.constraints,
        [Predicate::Not(Arc::new(frame_is_empty))]
    );
}

#[cfg(feature = "z3")]
#[test]
fn narrows_a_closed_list_pattern_into_an_empty_subject_frame() {
    let definition = closed_collection_frame_definition();
    let subject = Pattern {
        term: internal_term(
            &definition,
            r#"listState{}(listConcat{}(listItem{}(\dv{SortElement{}}("first")), FRAME:SortList{}))"#,
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("closed List matching should produce applied and complementary branches");
    };
    let [branch] = branches.as_slice() else {
        panic!("the empty-frame assignment should be unique: {branches:?}");
    };
    let frame_is_empty = Predicate::Equals(
        internal_term(&definition, "FRAME:SortList{}"),
        internal_term(&definition, "listUnit{}()"),
    );

    assert_eq!(
        branch.pattern.term,
        internal_term(&definition, "listDone{}()")
    );
    assert_eq!(
        branch.pattern.constraints.as_slice(),
        std::slice::from_ref(&frame_is_empty)
    );
    assert_eq!(remainder.pattern.term, subject.term);
    assert_eq!(
        remainder.pattern.constraints,
        [Predicate::Not(Arc::new(frame_is_empty))]
    );
}

/// The absence of the one key of `joined`, a single-entry map or single-element set beside a
/// rest, from that rest: the obligation a definition without a membership function states for
/// the entry.
#[cfg(feature = "z3")]
fn absence_in(joined: &Term) -> Predicate {
    use k_rust_backend::rule::{Absence, KeyedCollection};
    match joined.kind() {
        TermKind::Map {
            definition,
            entries,
            rest: Some(rest),
        } if entries.len() == 1 => Absence::predicate(
            KeyedCollection::Map(definition.clone()),
            entries.first().expect("one entry").0.clone(),
            rest.clone(),
        ),
        TermKind::Set {
            definition,
            elements,
            rest: Some(rest),
        } if elements.len() == 1 => Absence::predicate(
            KeyedCollection::Set(definition.clone()),
            elements.first().expect("one element").clone(),
            rest.clone(),
        ),
        _ => panic!("one entry beside a rest: {joined:?}"),
    }
}

#[cfg(feature = "z3")]
#[test]
fn branches_for_set_elements_while_preserving_an_open_subject_frame() {
    let definition = set_selection_definition();
    let first = r#"\dv{SortElement{}}("first")"#;
    let second = r#"\dv{SortElement{}}("second")"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!(
                "state{{}}(setConcat{{}}(setConcat{{}}(setItem{{}}({first}), setItem{{}}({second})), SUBJECTREST:SortSet{{}}))"
            ),
        ),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();

    // `SortSet`'s element is declared at `SortElement`, not `KItem`, so it is no library Set:
    // the frame branch's disequalities and absences, which state its set's elements pairwise
    // different, are the reading `hook-carries` of hook-at-declared-sort, which a default-mode
    // scope takes, recording it.
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    let result = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver);
    assert_eq!(scope.readings(), [HOOK_CARRIES]);
    drop(scope);
    let RewriteResult::Branch {
        branches,
        remainder,
        ..
    } = result.clone()
    else {
        panic!(
            "set selection should preserve the opaque subject frame in every branch: {result:#?}"
        );
    };
    let mut actual = branches
        .iter()
        .map(|branch| branch.pattern.term.clone())
        .collect::<Vec<_>>();
    actual.sort();
    let mut expected = vec![
        internal_term(
            &definition,
            &format!(
                "picked{{}}({first}, setConcat{{}}(setItem{{}}({second}), SUBJECTREST:SortSet{{}}))"
            ),
        ),
        internal_term(
            &definition,
            &format!(
                "picked{{}}({second}, setConcat{{}}(setItem{{}}({first}), SUBJECTREST:SortSet{{}}))"
            ),
        ),
    ];
    let fresh_frame = Variable::new("Ex#Frame!0", Sort::simple("SortSet"));
    let fresh_element = Variable::new("Ex#ELEMENT!1", Sort::simple("SortElement"));
    let fresh_terms = Substitution::from([
        (
            Variable::new("FRAME", Sort::simple("SortSet")),
            Term::variable(fresh_frame.clone()),
        ),
        (
            Variable::new("RULEELEMENT", Sort::simple("SortElement")),
            Term::variable(fresh_element.clone()),
        ),
    ]);
    expected.push(substitute(
            &internal_term(
                &definition,
                &format!(
                    "picked{{}}(RULEELEMENT:SortElement{{}}, setConcat{{}}(setConcat{{}}(setItem{{}}({first}), setItem{{}}({second})), FRAME:SortSet{{}}))"
                ),
            ),
            &fresh_terms,
        ));
    expected.sort();

    assert_eq!(actual, expected);
    assert!(
        branches
            .iter()
            .all(|branch| !branch.pattern.constraints.is_empty())
    );
    let frame_branch = branches
        .iter()
        .find(|branch| {
            branch
                .pattern
                .term
                .attributes()
                .variables
                .contains(&fresh_frame)
        })
        .expect("one branch should move the rule element into the subject frame");
    let assigned_frame = substitute(
        &internal_term(
            &definition,
            "setConcat{}(setItem{}(RULEELEMENT:SortElement{}), FRAME:SortSet{})",
        ),
        &fresh_terms,
    );
    assert!(
        frame_branch
            .pattern
            .constraints
            .contains(&Predicate::Equals(
                internal_term(&definition, "SUBJECTREST:SortSet{}"),
                assigned_frame,
            ))
    );
    let first_element = internal_term(&definition, first);
    let second_element = internal_term(&definition, second);
    let fresh_element_term = Term::variable(fresh_element.clone());
    for explicit in [&first_element, &second_element] {
        assert!(frame_branch.pattern.constraints.iter().any(|predicate| {
            matches!(predicate, Predicate::Not(inner)
                    if matches!(inner.as_ref(), Predicate::Equals(left, right)
                        if (left == explicit && right == &fresh_element_term)
                            || (left == &fresh_element_term && right == explicit)))
        }));
    }
    // The definition declares no `SET.in` function, so each element's absence from the frame
    // is the absence atom.
    for element in [first, second, "RULEELEMENT:SortElement{}"] {
        let joined = substitute(
            &internal_term(
                &definition,
                &format!("setConcat{{}}(setItem{{}}({element}), FRAME:SortSet{{}})"),
            ),
            &fresh_terms,
        );
        assert!(
            frame_branch
                .pattern
                .constraints
                .contains(&absence_in(&joined)),
            "{element}"
        );
    }
    assert!(remainder.is_some());
}

#[cfg(feature = "z3")]
#[test]
fn rewrites_after_cancelling_common_opaque_set_chunks() {
    let definition = opaque_set_narrowing_definition();
    let subject = Pattern {
        term: internal_term(
            &definition,
            "state{}(setConcat{}(setItem{}(CONFIG:SortElement{}), setConcat{}(opaqueA{}(), setConcat{}(opaqueB{}(), setConcat{}(REST:SortSet{}, opaqueA{}())))))",
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(_),
        ..
    } = taking_hook_carries(|| {
        rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    })
    else {
        panic!("common opaque chunks should cancel before Set frame narrowing");
    };
    let [branch] = branches.as_slice() else {
        panic!("the residual Set frame has one solution: {branches:?}");
    };
    let TermKind::Application {
        symbol, arguments, ..
    } = branch.pattern.term.kind()
    else {
        panic!("rewrite result should be selected(RULE)");
    };
    assert_eq!(symbol.name.as_ref(), "selected");
    let [selected] = arguments.as_slice() else {
        panic!("selected should retain one element");
    };
    assert_eq!(
        selected,
        &internal_term(&definition, "CONFIG:SortElement{}")
    );
    assert!(
        branch.pattern.constraints.contains(&Predicate::Equals(
            internal_term(&definition, "REST:SortSet{}"),
            internal_term(&definition, "setUnit{}()"),
        )),
        "missing residual frame binding: {:#?}",
        branch.pattern.constraints
    );
    assert!(
        branch
            .pattern
            .constraints
            .contains(&Predicate::Ceil(internal_term(
                &definition,
                "setConcat{}(opaqueA{}(), setConcat{}(opaqueB{}(), opaqueB{}()))",
            ),))
    );
}

#[test]
fn branches_for_every_concrete_map_key_selection() {
    let definition = map_selection_definition();
    let first_key = r#"inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("first"))"#;
    let first_value = r#"inj{SortValue{}, SortKItem{}}(\dv{SortValue{}}("first-value"))"#;
    let second_key = r#"inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("second"))"#;
    let second_value = r#"inj{SortValue{}, SortKItem{}}(\dv{SortValue{}}("second-value"))"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!(
                "mapState{{}}(mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), mapItem{{}}({second_key}, {second_value})))"
            ),
        ),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: None,
        ..
    } = rewrite_step(&definition, &subject, &mut fresh)
    else {
        panic!("map selection should produce one exhaustive branch per key");
    };
    let mut actual = branches
        .iter()
        .map(|branch| branch.pattern.term.clone())
        .collect::<Vec<_>>();
    actual.sort();
    let mut expected = vec![
        internal_term(
            &definition,
            &format!(
                "mapPicked{{}}({first_key}, {first_value}, mapItem{{}}({second_key}, {second_value}))"
            ),
        ),
        internal_term(
            &definition,
            &format!(
                "mapPicked{{}}({second_key}, {second_value}, mapItem{{}}({first_key}, {first_value}))"
            ),
        ),
    ];
    expected.sort();

    assert_eq!(actual, expected);
    assert!(
        branches
            .iter()
            .all(|branch| branch.pattern.constraints.is_empty())
    );
}

#[cfg(feature = "z3")]
#[test]
fn narrows_an_open_configuration_map_against_a_closed_rule_map() {
    let definition = closed_map_narrowing_definition();
    let subject = Pattern {
        term: internal_term(
            &definition,
            "mapState{}(mapConcat{}(mapItem{}(KEY:SortKey{}, VALUE:SortValue{}), REST:SortMap{}))",
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(_),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("symmetric Map unification should narrow both entry choices");
    };
    assert_eq!(branches.len(), 2);
    assert!(
        branches
            .iter()
            .all(|branch| branch.pattern.term == internal_term(&definition, "done{}()"))
    );

    for (key, value, remainder_key, remainder_value) in [
        ("first", "first-value", "second", "second-value"),
        ("second", "second-value", "first", "first-value"),
    ] {
        let key_binding = Predicate::Equals(
            internal_term(&definition, "KEY:SortKey{}"),
            internal_term(&definition, &format!(r#"\dv{{SortKey{{}}}}("{key}")"#)),
        );
        let value_binding = Predicate::Equals(
            internal_term(&definition, "VALUE:SortValue{}"),
            internal_term(&definition, &format!(r#"\dv{{SortValue{{}}}}("{value}")"#)),
        );
        let rest_binding = Predicate::Equals(
            internal_term(&definition, "REST:SortMap{}"),
            internal_term(
                &definition,
                &format!(
                    r#"mapItem{{}}(\dv{{SortKey{{}}}}("{remainder_key}"), \dv{{SortValue{{}}}}("{remainder_value}"))"#
                ),
            ),
        );
        assert!(branches.iter().any(|branch| {
            branch.pattern.constraints.contains(&key_binding)
                && branch.pattern.constraints.contains(&value_binding)
                && branch.pattern.constraints.contains(&rest_binding)
        }));
    }
}

#[cfg(feature = "z3")]
#[test]
fn composes_function_and_collection_unification_before_rewriting() {
    let definition = closed_map_narrowing_definition();
    let subject = Pattern {
        term: internal_term(
            &definition,
            "mixedState{}(CONFIG:SortValue{}, mapConcat{}(mapItem{}(KEY:SortKey{}, VALUE:SortValue{}), REST:SortMap{}))",
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(_),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("mixed first-order and collection equations should produce rewrite branches");
    };
    assert_eq!(branches.len(), 2);

    let mut selected_keys = Vec::new();
    for branch in &branches {
        let TermKind::Application {
            symbol, arguments, ..
        } = branch.pattern.term.kind()
        else {
            panic!("rewrite result should be selected(RULE)");
        };
        assert_eq!(symbol.name.as_ref(), "selected");
        let [fresh_rule] = arguments.as_slice() else {
            panic!("selected should retain exactly one fresh rule variable");
        };
        assert!(matches!(fresh_rule.kind(), TermKind::Variable(variable)
                if variable.name.starts_with("Ex#RULE")));
        let configuration_binding = Predicate::Equals(
            internal_term(&definition, "CONFIG:SortValue{}"),
            Term::application(
                definition.symbols()["select"].clone(),
                Vec::new(),
                vec![fresh_rule.clone()],
            ),
        );
        assert!(branch.pattern.constraints.contains(&configuration_binding));

        let key_binding = branch.pattern.constraints.iter().find_map(|predicate| {
            let Predicate::Equals(left, right) = predicate else {
                return None;
            };
            (left == &internal_term(&definition, "KEY:SortKey{}")).then_some(right.clone())
        });
        selected_keys.push(key_binding.expect("each branch should constrain the Map key"));
    }
    selected_keys.sort();
    assert_eq!(
        selected_keys,
        [
            internal_term(&definition, r#"\dv{SortKey{}}("first")"#),
            internal_term(&definition, r#"\dv{SortKey{}}("second")"#),
        ]
    );
}

#[cfg(feature = "z3")]
#[test]
fn narrows_concrete_rule_map_keys_against_symbolic_configuration_keys() {
    let definition = symbolic_map_key_definition();
    let wanted = r#"\dv{SortKey{}}("wanted")"#;
    let selected_value = r#"inj{SortValue{}, SortKItem{}}(\dv{SortValue{}}("selected"))"#;
    let other_key = r#"inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("other"))"#;
    let other_value = r#"inj{SortValue{}, SortKItem{}}(\dv{SortValue{}}("other-value"))"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!(
                "mapState{{}}(mapConcat{{}}(mapItem{{}}(inj{{SortKey{{}}, SortKItem{{}}}}(KEY:SortKey{{}}), {selected_value}), mapItem{{}}({other_key}, {other_value})))"
            ),
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("symbolic key selection should retain its complementary branch");
    };
    let [branch] = branches.as_slice() else {
        panic!("expected one symbolic key selection, found {branches:?}");
    };
    assert_eq!(
        branch.pattern.term,
        internal_term(
            &definition,
            &format!("mapPicked{{}}({selected_value}, mapItem{{}}({other_key}, {other_value}))")
        )
    );
    let selected = Predicate::Equals(
        internal_term(&definition, "KEY:SortKey{}"),
        internal_term(&definition, wanted),
    );
    assert_eq!(
        branch.pattern.constraints.as_slice(),
        std::slice::from_ref(&selected)
    );
    assert_eq!(
        remainder.pattern.constraints,
        [Predicate::Not(Arc::new(selected))]
    );
}

#[cfg(feature = "z3")]
#[test]
fn does_not_rebind_configuration_variables_during_map_matching() {
    let definition = shared_symbolic_map_key_definition();
    let entry = internal_term(&definition, "ENTRY:SortKey{}");
    let requested = internal_term(&definition, "REQUESTED:SortKey{}");
    let subject = Pattern {
        term: internal_term(
            &definition,
            "request{}(mapConcat{}(mapItem{}(ENTRY:SortKey{}, VALUE:SortValue{}), MAP:SortMap{}), REQUESTED:SortKey{})",
        ),
        constraints: vec![Predicate::Not(Arc::new(Predicate::Equals(
            entry, requested,
        )))],
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let result = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver);
    let RewriteResult::Branch { branches, .. } = result else {
        panic!("explicit and subject-frame selections should branch: {result:?}");
    };

    assert_eq!(branches.len(), 3);
    assert!(
        branches
            .iter()
            .any(|branch| branch.pattern.term == internal_term(&definition, "different{}()"))
    );
    assert!(branches.iter().all(|branch| {
        branch
            .substitution
            .keys()
            .all(|variable| variable.name.starts_with("Rule#"))
    }));
}

#[cfg(feature = "z3")]
#[test]
fn branches_for_map_keys_while_preserving_an_open_subject_frame() {
    let definition = map_selection_definition();
    let first_key = r#"inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("first"))"#;
    let first_value = r#"inj{SortValue{}, SortKItem{}}(\dv{SortValue{}}("first-value"))"#;
    let second_key = r#"inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("second"))"#;
    let second_value = r#"inj{SortValue{}, SortKItem{}}(\dv{SortValue{}}("second-value"))"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!(
                "mapState{{}}(mapConcat{{}}(mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), mapItem{{}}({second_key}, {second_value})), SUBJECTREST:SortMap{{}}))"
            ),
        ),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();

    let result = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver);
    let RewriteResult::Branch {
        branches,
        remainder,
        ..
    } = result.clone()
    else {
        panic!(
            "map selection should preserve the opaque subject frame in every branch: {result:#?}"
        );
    };
    let mut actual = branches
        .iter()
        .map(|branch| branch.pattern.term.clone())
        .collect::<Vec<_>>();
    actual.sort();
    let mut expected = vec![
        internal_term(
            &definition,
            &format!(
                "mapPicked{{}}({first_key}, {first_value}, mapConcat{{}}(mapItem{{}}({second_key}, {second_value}), SUBJECTREST:SortMap{{}}))"
            ),
        ),
        internal_term(
            &definition,
            &format!(
                "mapPicked{{}}({second_key}, {second_value}, mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), SUBJECTREST:SortMap{{}}))"
            ),
        ),
    ];
    let fresh_frame = Variable::new("Ex#Frame!0", Sort::simple("SortMap"));
    let fresh_key = Variable::new("Ex#KEY!1", Sort::simple("SortKItem"));
    let fresh_value = Variable::new("Ex#VALUE!2", Sort::simple("SortKItem"));
    let fresh_terms = Substitution::from([
        (
            Variable::new("FRAME", Sort::simple("SortMap")),
            Term::variable(fresh_frame.clone()),
        ),
        (
            Variable::new("RULEKEY", Sort::simple("SortKItem")),
            Term::variable(fresh_key.clone()),
        ),
        (
            Variable::new("RULEVALUE", Sort::simple("SortKItem")),
            Term::variable(fresh_value.clone()),
        ),
    ]);
    expected.push(substitute(
            &internal_term(
                &definition,
                &format!(
                    "mapPicked{{}}(RULEKEY:SortKItem{{}}, RULEVALUE:SortKItem{{}}, mapConcat{{}}(mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), mapItem{{}}({second_key}, {second_value})), FRAME:SortMap{{}}))"
                ),
            ),
            &fresh_terms,
        ));
    expected.sort();

    assert_eq!(actual, expected);
    assert!(
        branches
            .iter()
            .all(|branch| !branch.pattern.constraints.is_empty())
    );
    let frame_branch = branches
        .iter()
        .find(|branch| {
            branch
                .pattern
                .term
                .attributes()
                .variables
                .contains(&fresh_frame)
        })
        .expect("one branch should move the rule entry into the subject frame");
    let assigned_frame = substitute(
        &internal_term(
            &definition,
            "mapConcat{}(mapItem{}(RULEKEY:SortKItem{}, RULEVALUE:SortKItem{}), FRAME:SortMap{})",
        ),
        &fresh_terms,
    );
    assert!(
        frame_branch
            .pattern
            .constraints
            .contains(&Predicate::Equals(
                internal_term(&definition, "SUBJECTREST:SortMap{}"),
                assigned_frame,
            ))
    );
    let first = internal_term(&definition, first_key);
    let second = internal_term(&definition, second_key);
    let fresh_key_term = Term::variable(fresh_key.clone());
    for explicit in [&first, &second] {
        assert!(frame_branch.pattern.constraints.iter().any(|predicate| {
            matches!(predicate, Predicate::Not(inner)
                    if matches!(inner.as_ref(), Predicate::Equals(left, right)
                        if (left == explicit && right == &fresh_key_term)
                            || (left == &fresh_key_term && right == explicit)))
        }));
    }
    // The definition declares no `MAP.in_keys` function, so each key's absence from the frame
    // is the absence atom, whatever the value.
    for (key, value) in [
        (first_key, first_value),
        (second_key, second_value),
        ("RULEKEY:SortKItem{}", "RULEVALUE:SortKItem{}"),
    ] {
        let joined = substitute(
            &internal_term(
                &definition,
                &format!("mapConcat{{}}(mapItem{{}}({key}, {value}), FRAME:SortMap{{}})"),
            ),
            &fresh_terms,
        );
        assert!(
            frame_branch
                .pattern
                .constraints
                .contains(&absence_in(&joined)),
            "{key}"
        );
    }
    let remainder = remainder.expect("symbolic selection should retain a complement");
    let quantified = remainder
        .pattern
        .constraints
        .iter()
        .filter_map(|predicate| {
            let Predicate::Not(complement) = predicate else {
                return None;
            };
            let mut quantified = BTreeSet::new();
            let mut complement = complement.as_ref();
            while let Predicate::Exists(variable, body) = complement {
                quantified.insert(variable.clone());
                complement = body;
            }
            quantified.contains(&fresh_frame).then_some(quantified)
        })
        .next()
        .unwrap_or_else(|| panic!("the frame complement should be quantified: {remainder:#?}"));
    assert_eq!(
        quantified,
        BTreeSet::from([fresh_frame, fresh_key, fresh_value])
    );
}

#[cfg(feature = "z3")]
#[test]
fn emits_frame_definedness_on_the_single_entry_path() {
    let definition = map_selection_definition();
    let first_key = r#"inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("first"))"#;
    let first_value = r#"inj{SortValue{}, SortKItem{}}(\dv{SortValue{}}("first-value"))"#;
    let subject = Pattern {
        term: internal_term(
            &definition,
            &format!(
                "mapState{{}}(mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), SUBJECTREST:SortMap{{}}))"
            ),
        ),
        constraints: Vec::new(),
    };
    let mut fresh = FreshCounter::default();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();

    let RewriteResult::Branch {
        branches,
        remainder: Some(_),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("the explicit and subject-frame selections should both be retained");
    };
    assert_eq!(branches.len(), 2);
    let explicit_term = internal_term(
        &definition,
        &format!("mapPicked{{}}({first_key}, {first_value}, SUBJECTREST:SortMap{{}})"),
    );
    let explicit = branches
        .iter()
        .find(|branch| branch.pattern.term == explicit_term)
        .expect("one branch should select the explicit entry");
    // Without a `MAP.in_keys` function, the selected key's absence from the rest is the
    // absence atom.
    assert!(
        explicit
            .pattern
            .constraints
            .contains(&absence_in(&internal_term(
                &definition,
                &format!(
                    "mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), SUBJECTREST:SortMap{{}})"
                ),
            )))
    );
}

/// A rule that only updates the value bound to a key beside an opaque rest, in a definition
/// without `MAP.in_keys`. The key's absence from the rest is a fact about the key and the rest
/// alone. The first step consumes `a |-> zero() R`, so it carries that map's definedness, the
/// absence. The initial state's instances where the absence fails are those where the state
/// itself is undefined: they are no configuration, so the run gives them no leaf (no `Stuck`
/// remainder at depth 0) and names the absence in an `UndefinedInitialInstances` diagnostic.
/// From then on the path holds the absence, and each step's obligation, consumed or built, is
/// that same fact: no later step branches and the path condition does not grow with the depth.
#[cfg(feature = "z3")]
#[test]
fn updating_a_map_value_beside_an_opaque_rest_keeps_the_absence_obligation() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortKey{} [hasDomainValues{}()]
                sort SortValue{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol zero{}() : SortValue{} [constructor{}()]
                symbol succ{}(SortValue{}) : SortValue{} [constructor{}()]
                symbol mapState{}(SortMap{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        mapState{}(mapConcat{}(
                            mapItem{}(\dv{SortKey{}}("a"), VALUE:SortValue{}),
                            REST:SortMap{}
                        )),
                        \top{SortState{}}()
                    ),
                    mapState{}(mapConcat{}(
                        mapItem{}(\dv{SortKey{}}("a"), succ{}(VALUE:SortValue{})),
                        REST:SortMap{}
                    ))
                ) [label{}("increment")]
            endmodule []"#,
    )
    .expect("map definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("map definition should internalize");
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let subject = Pattern {
        term: internal_term(
            &definition,
            r#"mapState{}(mapConcat{}(mapItem{}(\dv{SortKey{}}("a"), zero{}()), R:SortMap{}))"#,
        ),
        constraints: Vec::new(),
    };

    let result = execute_with_solver(
        &definition,
        subject,
        ExecutionOptions {
            max_depth: 20,
            ..ExecutionOptions::default()
        },
        &solver,
    );

    let absence = absence_in(&internal_term(
        &definition,
        r#"mapConcat{}(mapItem{}(\dv{SortKey{}}("a"), zero{}()), R:SortMap{})"#,
    ));
    let [leaf] = result.leaves.as_slice() else {
        panic!(
            "expected only the depth-bounded leaf, found {} leaves: {:#?}",
            result.leaves.len(),
            result.leaves
        );
    };
    assert_eq!(leaf.halt_reason, HaltReason::DepthBound { open: None });
    assert_eq!(leaf.depth, 20);
    assert_eq!(
        leaf.pattern.constraints,
        vec![absence.clone()],
        "the path condition grew with the depth"
    );
    assert!(
        leaf.diagnostics
            .contains(&BackendDiagnostic::UndefinedInitialInstances {
                definedness: vec![absence]
            }),
        "{:#?}",
        leaf.diagnostics
    );
}

/// A rule that selects some entry of a map beside an opaque rest: the match splits the subject
/// `a |-> zero() R` by unification, and on the branch that takes the entry from `R` it binds
/// `R = (K |-> V) F`, stating the definedness of the map that binding builds (`a`, `K` absent
/// from `F`, `a` distinct from `K`). The step consumes the subject's map, whose definedness on
/// that branch is the same fact, so it is stated of the bound map and adds nothing: no
/// constraint restates the absence of `a` from `(K |-> V) F`. With `MAP.in_keys` declared an
/// absence is an `in_keys` term, which a substitution into `\not(in_keys(a, R))` would leave
/// undecomposed.
///
/// Of those facts the leaf states the binding, `a` distinct from `K` and `a` absent from `F`;
/// `K` absent from `F` is implied by the binding and is not a constraint of its own. `R` is an
/// element variable, so `R = (K |-> V) F` holds only where the map literal denotes an element,
/// and `(K |-> V) F` is defined exactly where `K` is not a key of `F` (an equality with an
/// undefined side and a defined one is false). The solver reads the binding with that domain,
/// so the absence is valid beside it and the conjunction without it is the same predicate.
#[cfg(feature = "z3")]
#[test]
fn a_consumed_map_split_by_unification_is_charged_as_the_binding_builds_it() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortKey{} [hasDomainValues{}()]
                sort SortValue{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-symbol inKeys{}(SortKey{}, SortMap{}) : SortBool{}
                    [function{}(), total{}(), hook{}("MAP.in_keys")]
                symbol zero{}() : SortValue{} [constructor{}()]
                symbol mapState{}(SortMap{}) : SortState{} [constructor{}()]
                symbol done{}(SortMap{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        mapState{}(mapConcat{}(
                            mapItem{}(KEY:SortKey{}, VALUE:SortValue{}),
                            REST:SortMap{}
                        )),
                        \top{SortState{}}()
                    ),
                    done{}(REST:SortMap{})
                ) [label{}("select")]
            endmodule []"#,
    )
    .expect("map definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("map definition should internalize");
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let subject = Pattern {
        term: internal_term(
            &definition,
            r#"mapState{}(mapConcat{}(mapItem{}(\dv{SortKey{}}("a"), zero{}()), R:SortMap{}))"#,
        ),
        constraints: Vec::new(),
    };
    let result = execute_with_solver(
        &definition,
        subject,
        ExecutionOptions {
            max_depth: 1,
            ..ExecutionOptions::default()
        },
        &solver,
    );
    let rest = internal_term(&definition, "R:SortMap{}");
    let binds_the_rest =
        |predicate: &Predicate| matches!(predicate, Predicate::Equals(left, _) if *left == rest);
    let [frame] = result
        .leaves
        .iter()
        .filter(|leaf| leaf.pattern.constraints.iter().any(binds_the_rest))
        .collect::<Vec<_>>()[..]
    else {
        panic!(
            "expected one branch taking the entry from R: {:?}",
            result.leaves
        );
    };
    assert_eq!(frame.halt_reason, HaltReason::DepthBound { open: None });
    // `R = (K |-> V) F`, `a` distinct from `K`, and `a` absent from `F`; `K` absent from `F` is
    // the binding's own consequence.
    assert_eq!(
        frame.pattern.constraints.len(),
        3,
        "{:#?}",
        frame.pattern.constraints
    );
}

/// The same absence stated by the path rather than by the rule's left-hand side: the state
/// knows `\ceil(a |-> zero() R)`, which is the absence of `a` from `R`, and a rule whose
/// left-hand side holds no map builds `a |-> succ(zero()) R`. Its right-hand side's absence
/// obligation is that fact, whatever the value, so it is neither branched on nor restated.
#[cfg(feature = "z3")]
#[test]
fn a_path_fact_states_the_absence_obligation_of_an_updated_value() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortKey{} [hasDomainValues{}()]
                sort SortValue{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol zero{}() : SortValue{} [constructor{}()]
                symbol succ{}(SortValue{}) : SortValue{} [constructor{}()]
                symbol hold{}(SortValue{}, SortMap{}) : SortState{} [constructor{}()]
                symbol mapState{}(SortMap{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        hold{}(VALUE:SortValue{}, REST:SortMap{}),
                        \top{SortState{}}()
                    ),
                    mapState{}(mapConcat{}(
                        mapItem{}(\dv{SortKey{}}("a"), succ{}(VALUE:SortValue{})),
                        REST:SortMap{}
                    ))
                ) [label{}("build")]
            endmodule []"#,
    )
    .expect("map definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("map definition should internalize");
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let fact = Predicate::Ceil(internal_term(
        &definition,
        r#"mapConcat{}(mapItem{}(\dv{SortKey{}}("a"), zero{}()), R:SortMap{})"#,
    ));
    let subject = Pattern {
        term: internal_term(&definition, "hold{}(zero{}(), R:SortMap{})"),
        constraints: vec![fact.clone()],
    };

    let result = execute_with_solver(&definition, subject, ExecutionOptions::default(), &solver);

    let [leaf] = result.leaves.as_slice() else {
        panic!(
            "expected one leaf, found {} leaves: {:?}",
            result.leaves.len(),
            result
                .leaves
                .iter()
                .map(|leaf| &leaf.halt_reason)
                .collect::<Vec<_>>()
        );
    };
    assert_eq!(leaf.halt_reason, HaltReason::Stuck);
    assert_eq!(
        leaf.pattern.term,
        internal_term(
            &definition,
            r#"mapState{}(mapConcat{}(mapItem{}(\dv{SortKey{}}("a"), succ{}(zero{}())), R:SortMap{}))"#,
        )
    );
    // The fact as the path keeps it once simplified: `zero()` is defined, so what remains is
    // the absence.
    assert_eq!(
        leaf.pattern.constraints,
        vec![absence_in(match &fact {
            Predicate::Ceil(joined) => joined,
            _ => unreachable!(),
        })]
    );
}

/// A map sort without `MAP.in_keys` and three rules that update the value bound to the key
/// `a` beside an opaque rest, each through another path to the right-hand side's definedness:
/// a `requires` clause over the updated map (`sReq`), hooked functions whose arguments hold the
/// map (`sHook`), and the map beside an undefined partial application (`sOther`).
#[cfg(feature = "z3")]
fn absence_update_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortKey{} [hasDomainValues{}()]
                sort SortValue{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-symbol mapUpdate{}(SortMap{}, SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.update")]
                hooked-symbol mapLookup{}(SortMap{}, SortKey{}) : SortValue{}
                    [function{}(), hook{}("MAP.lookup")]
                symbol zero{}() : SortValue{} [constructor{}()]
                symbol succ{}(SortValue{}) : SortValue{} [constructor{}()]
                symbol ok{}(SortMap{}) : SortBool{} [function{}(), total{}()]
                symbol inc{}(SortValue{}) : SortValue{} [function{}()]
                symbol sReq{}(SortMap{}) : SortState{} [constructor{}()]
                symbol sHook{}(SortMap{}) : SortState{} [constructor{}()]
                symbol sOther{}(SortMap{}, SortValue{}) : SortState{} [constructor{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortBool{}, R}(
                        ok{}(M:SortMap{}),
                        \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}())
                    )
                ) [label{}("ok"), simplification{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        sReq{}(mapConcat{}(
                            mapItem{}(\dv{SortKey{}}("a"), VALUE:SortValue{}),
                            REST:SortMap{}
                        )),
                        \equals{SortBool{}, SortState{}}(
                            ok{}(mapConcat{}(
                                mapItem{}(\dv{SortKey{}}("a"), succ{}(VALUE:SortValue{})),
                                REST:SortMap{}
                            )),
                            \dv{SortBool{}}("true")
                        )
                    ),
                    sReq{}(mapConcat{}(
                        mapItem{}(\dv{SortKey{}}("a"), succ{}(VALUE:SortValue{})),
                        REST:SortMap{}
                    ))
                ) [label{}("req")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(sHook{}(M:SortMap{}), \top{SortState{}}()),
                    sHook{}(mapUpdate{}(
                        M:SortMap{},
                        \dv{SortKey{}}("a"),
                        succ{}(mapLookup{}(M:SortMap{}, \dv{SortKey{}}("a")))
                    ))
                ) [label{}("hook")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        sOther{}(
                            mapConcat{}(
                                mapItem{}(\dv{SortKey{}}("a"), VALUE:SortValue{}),
                                REST:SortMap{}
                            ),
                            X:SortValue{}
                        ),
                        \top{SortState{}}()
                    ),
                    sOther{}(
                        mapConcat{}(
                            mapItem{}(\dv{SortKey{}}("a"), succ{}(VALUE:SortValue{})),
                            REST:SortMap{}
                        ),
                        inc{}(X:SortValue{})
                    )
                ) [label{}("other")]
            endmodule []"#,
    )
    .expect("map definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("map definition should internalize")
}

/// The halt reason, depth and constraint count of each leaf of executing `state` over
/// `a |-> zero() R` (`sOther` also holding `zero()`) to depth 8, and the most absence atoms
/// one leaf's path condition holds.
#[cfg(feature = "z3")]
fn absence_update_leaves(
    state: &str,
    assume_initial_defined: bool,
) -> (Vec<(String, u64, usize)>, usize) {
    let definition = absence_update_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let map = r#"mapConcat{}(mapItem{}(\dv{SortKey{}}("a"), zero{}()), R:SortMap{})"#;
    let term = if state == "sOther" {
        format!("sOther{{}}({map}, zero{{}}())")
    } else {
        format!("{state}{{}}({map})")
    };
    let subject = Pattern {
        term: internal_term(&definition, &term),
        constraints: Vec::new(),
    };
    let result = execute_with_solver(
        &definition,
        subject,
        ExecutionOptions {
            max_depth: 8,
            assume_initial_defined,
            ..ExecutionOptions::default()
        },
        &solver,
    );
    let leaves = result
        .leaves
        .iter()
        .map(|leaf| {
            let reason = format!("{:?}", leaf.halt_reason);
            let kind = reason
                .split(|character: char| !character.is_alphanumeric())
                .next()
                .unwrap_or_default()
                .to_owned();
            (kind, leaf.depth, leaf.pattern.constraints.len())
        })
        .collect();
    let absences = result
        .leaves
        .iter()
        .map(|leaf| {
            leaf.pattern
                .constraints
                .iter()
                .filter(|predicate| matches!(predicate, Predicate::Absent(_)))
                .count()
        })
        .max()
        .unwrap_or_default();
    (leaves, absences)
}

/// Updating the value at a key beside an opaque rest restates one absence, whichever path
/// states the right-hand side's definedness: the `requires` clause's definedness and the
/// hooked functions' argument definedness meet the absence the path already holds, so no step
/// branches on it and the path condition does not grow with the depth. The leaves are those of
/// the backend that stated the absence with an ill-sorted `\in`, which was value-free too:
/// `sReq` and `sHook` reach the depth bound in one leaf, and `sOther`, whose undefined `inc`
/// application leaves a `Trivial` remainder and one more obligation at every step, keeps
/// exactly that shape and no more than one absence. Its first step consumes `a |-> zero() R`
/// and so carries the absence, as every later step finds it on the path: its `Trivial`
/// remainder holds one more constraint than the step count alone gives. The `DepthBound`
/// leaf holds the absence and only the last step's obligation `\ceil(inc^7(zero()))`: symbol
/// application is strict, so that obligation entails `\ceil(inc^k(zero()))` for every `k < 7`,
/// and the solver, reading a partial application's domain with its arguments' domains, shows
/// each earlier obligation entailed and the leaf's simplification drops it; the leaf's
/// instances are the same as with all seven obligations. Where the initial
/// state's definedness is not assumed, its instances without the absence are those where the
/// state itself is undefined, so they have no leaf, assumed or not; the first step's own
/// obligation states the absence on the unassumed path.
#[cfg(feature = "z3")]
#[test]
fn updating_a_value_through_requires_or_hooks_restates_one_absence() {
    let leaves = |cases: &[(&str, u64, usize)]| {
        cases
            .iter()
            .map(|(kind, depth, constraints)| ((*kind).to_owned(), *depth, *constraints))
            .collect::<Vec<_>>()
    };
    let unassumed = leaves(&[("DepthBound", 8, 1)]);
    let assumed = leaves(&[("DepthBound", 8, 0)]);
    for state in ["sReq", "sHook"] {
        assert_eq!(
            absence_update_leaves(state, false),
            (unassumed.clone(), 1),
            "{state}"
        );
        assert_eq!(
            absence_update_leaves(state, true),
            (assumed.clone(), 0),
            "{state}"
        );
    }
    let other = |first: usize| {
        let mut cases = (0..8)
            .map(|depth| ("Trivial".to_owned(), depth as u64, depth + first))
            .collect::<Vec<_>>();
        cases.push(("DepthBound".to_owned(), 8, first));
        cases
    };
    assert_eq!(absence_update_leaves("sOther", false), (other(2), 1));
    assert_eq!(absence_update_leaves("sOther", true), (other(1), 0));
}

#[cfg(feature = "z3")]
#[test]
fn decomposes_false_map_membership_over_known_entries_and_a_remainder() {
    let definition = map_not_in_keys_rewrite_definition();
    let subject = Pattern {
        term: internal_term(
            &definition,
            r#"state{}(\dv{SortBool{}}("false"), SYMBOLIC:SortKey{})"#,
        ),
        constraints: Vec::new(),
    };
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = FreshCounter::default();

    let RewriteResult::Branch { branches, .. } =
        rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
    else {
        panic!("false map membership should produce a constrained rewrite branch");
    };
    let [branch] = branches.as_slice() else {
        panic!("expected one map membership branch, found {branches:?}");
    };
    assert!(branch.pattern.constraints.iter().any(|condition| {
            matches!(condition, Predicate::Not(inner) if matches!(inner.as_ref(), Predicate::Equals(..)))
        }));
    let membership_conditions = branch
        .pattern
        .constraints
        .iter()
        .filter(|condition| {
            let term = match condition {
                Predicate::Equals(left, _) => Some(left),
                Predicate::Not(inner) => match inner.as_ref() {
                    Predicate::Term(term) => Some(term),
                    _ => None,
                },
                _ => None,
            };
            term.is_some_and(|term| {
                matches!(term.kind(), TermKind::Application { symbol, .. }
                        if symbol.attributes.hook.as_deref() == Some("MAP.in_keys"))
            })
        })
        .count();
    assert_eq!(membership_conditions, 2);
}

/// `f(I) => I` over a partial `partial`, so a loop-head state carries the definedness of the
/// operand `f` discarded from under the constructor-like `wrap`.
fn leaf_normal_form_definition(rules: &str) -> BackendDefinition {
    definition(&format!(
        r#"
            symbol partial{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
            symbol f{{}}(SortS{{}}) : SortS{{}} [function{{}}(), total{{}}()]
            axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortS{{}}, R}}(
                f{{}}(I:SortS{{}}), \and{{SortS{{}}}}(I:SortS{{}}, \top{{SortS{{}}}}())
            )) [label{{}}("identity"), simplification{{}}()]
            {rules}
            "#
    ))
}

fn simplification_ids(leaf: &ExecutionLeaf) -> Vec<&str> {
    leaf.trace
        .iter()
        .filter(|entry| entry.kind == TraceKind::Simplification)
        .map(|entry| entry.unique_id.as_str())
        .collect()
}

/// The leaf `C[t] /\ \ceil(t)` the loop head builds for `wrap(f(partial("v")))` is externalised
/// as `C[t]`: `wrap` is a total context and application is strict, so the conjunct is entailed.
/// The obligation of an operand that occurs only under a partial symbol is not entailed and
/// stays. The same normal form holds whichever reason halts the state.
fn assert_leaves_in_normal_form(
    definition: &BackendDefinition,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
    expected_halt: impl Fn(&HaltReason) -> bool,
) {
    let entailed = execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, r#"wrap{}(f{}(partial{}(\dv{SortS{}}("v"))))"#),
            constraints: Vec::new(),
        },
        options.clone(),
        solver,
    );
    let [leaf] = entailed.leaves.as_slice() else {
        panic!("expected one leaf, found {:?}", entailed.leaves);
    };
    assert!(expected_halt(&leaf.halt_reason), "{:?}", leaf.halt_reason);
    assert_eq!(
        leaf.pattern.term,
        internal_term(definition, r#"wrap{}(partial{}(\dv{SortS{}}("v")))"#)
    );
    assert_eq!(leaf.pattern.constraints, Vec::new(), "{leaf:#?}");
    // The loop head applied the equation once; the externalisation applied nothing new.
    assert_eq!(simplification_ids(leaf), ["identity"]);

    let nested = execute_with_solver(
        definition,
        Pattern {
            term: internal_term(
                definition,
                r#"wrap{}(f{}(partial{}(partial{}(\dv{SortS{}}("v")))))"#,
            ),
            constraints: Vec::new(),
        },
        options,
        solver,
    );
    let [leaf] = nested.leaves.as_slice() else {
        panic!("expected one leaf, found {:?}", nested.leaves);
    };
    assert!(expected_halt(&leaf.halt_reason), "{:?}", leaf.halt_reason);
    assert_eq!(
        leaf.pattern.term,
        internal_term(
            definition,
            r#"wrap{}(partial{}(partial{}(\dv{SortS{}}("v"))))"#
        )
    );
    assert_eq!(
        leaf.pattern.constraints,
        vec![Predicate::Ceil(internal_term(
            definition,
            r#"partial{}(\dv{SortS{}}("v"))"#
        ))],
        "{leaf:#?}"
    );
    assert_eq!(simplification_ids(leaf), ["identity"]);
}

#[test]
fn a_stuck_leaf_is_externalised_in_the_simplifier_normal_form() {
    let definition = leaf_normal_form_definition("");

    assert_leaves_in_normal_form(
        &definition,
        ExecutionOptions::default(),
        &NoSolver,
        |halt_reason| matches!(halt_reason, HaltReason::Stuck),
    );
}

#[test]
fn a_depth_bounded_leaf_is_externalised_in_the_simplifier_normal_form() {
    let definition = leaf_normal_form_definition("");

    assert_leaves_in_normal_form(
        &definition,
        ExecutionOptions {
            max_depth: 0,
            ..ExecutionOptions::default()
        },
        &NoSolver,
        |halt_reason| matches!(halt_reason, HaltReason::DepthBound { open: None }),
    );
}

#[test]
fn an_indeterminate_leaf_is_externalised_in_the_simplifier_normal_form() {
    // The requires `partial(..) = "zero"` is undecidable by equations and the solver answers
    // Unknown, so the state halts as indeterminate; its pattern is still externalised in the
    // normal form and the reason is kept.
    let definition = leaf_normal_form_definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \equals{SortS{}, SortC{}}(X:SortS{}, \dv{SortS{}}("zero"))
                ),
                done{}(\dv{SortS{}}("conditional"))
            ) [label{}("conditional")]
            "#,
    );
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Unknown("fixed".into())),
        validity: Ok(Validity::Contingent),
    };

    assert_leaves_in_normal_form(
        &definition,
        ExecutionOptions::default(),
        &solver,
        |halt_reason| matches!(halt_reason, HaltReason::Indeterminate(_)),
    );
}

#[test]
fn a_stuck_leaf_discharges_a_constraint_the_solver_proves_valid() {
    // `partial("w") = "w"` is residual for the equation fixed point; a solver that proves it
    // valid (as a lemma axiom would) makes it redundant in the conjunction, so the leaf drops it.
    let definition = leaf_normal_form_definition("");
    let residual = Predicate::Equals(
        internal_term(&definition, r#"partial{}(\dv{SortS{}}("w"))"#),
        internal_term(&definition, r#"\dv{SortS{}}("w")"#),
    );
    let initial = Pattern {
        term: internal_term(&definition, r#"wrap{}(\dv{SortS{}}("v"))"#),
        constraints: vec![residual.clone()],
    };

    let open = execute_with_solver(
        &definition,
        initial.clone(),
        ExecutionOptions::default(),
        &FixedSolver {
            satisfiability: Ok(Satisfiability::Unknown("fixed".into())),
            validity: Ok(Validity::Contingent),
        },
    );
    let [leaf] = open.leaves.as_slice() else {
        panic!("expected one leaf, found {:?}", open.leaves);
    };
    assert!(matches!(leaf.halt_reason, HaltReason::Stuck));
    assert_eq!(leaf.pattern.constraints, vec![residual]);

    let discharged = execute_with_solver(
        &definition,
        initial,
        ExecutionOptions::default(),
        &FixedSolver {
            satisfiability: Ok(Satisfiability::Unknown("fixed".into())),
            validity: Ok(Validity::Valid),
        },
    );
    let [leaf] = discharged.leaves.as_slice() else {
        panic!("expected one leaf, found {:?}", discharged.leaves);
    };
    assert!(matches!(leaf.halt_reason, HaltReason::Stuck));
    assert_eq!(leaf.pattern.constraints, Vec::new(), "{leaf:#?}");
}

#[test]
fn an_untaken_partial_branch_splits_execution_into_a_guarded_leaf_and_a_trivial_one() {
    // `go() => done(#if true #then "1" #else undef() #fi)` with a partial `undef` that has no
    // equation: the conditional is strict, so the step's result is `done("1")` where `undef()`
    // is defined and no state where it is not. Execution reports both parts and nothing else.
    // Without a solver nothing shows that instances where `undef()` is undefined exist, so that
    // part's leaf ends `Indeterminate` for the missing solver, never `Trivial`
    // (`undecided_feasibility` has the contrast with a solver that decides the part).
    let definition = definition(
        r#"
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            symbol go{}() : SortC{} [constructor{}()]
            symbol undef{}() : SortS{} [function{}()]
            hooked-symbol ite{}(SortBool{}, SortS{}, SortS{}) : SortS{}
                [function{}(), total{}(), hook{}("KEQUAL.ite")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(go{}(), \top{SortC{}}()),
                done{}(ite{}(\dv{SortBool{}}("true"), \dv{SortS{}}("1"), undef{}()))
            ) [label{}("go")]
        "#,
    );
    let initial = Pattern {
        term: internal_term(&definition, "go{}()"),
        constraints: Vec::new(),
    };
    let obligation = Predicate::Defined(internal_term(&definition, "undef{}()"));

    let result = execute(&definition, initial.clone(), ExecutionOptions::default());
    let [first, second] = result.leaves.as_slice() else {
        panic!("expected two leaves, found {:#?}", result.leaves);
    };
    let (undecided, guarded) = if matches!(first.halt_reason, HaltReason::Indeterminate(_)) {
        (first, second)
    } else {
        (second, first)
    };
    assert!(
        matches!(
            &undecided.halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::Smt {
                rule_id,
                error: SmtError::Unavailable,
            }) if rule_id == "go"
        ),
        "{undecided:#?}"
    );
    assert_eq!(undecided.pattern.term, initial.term);
    assert_eq!(
        undecided.pattern.constraints,
        vec![Predicate::Not(Arc::new(obligation.clone()))],
        "{undecided:#?}"
    );
    assert!(
        matches!(guarded.halt_reason, HaltReason::Stuck),
        "{guarded:#?}"
    );
    assert_eq!(
        guarded.pattern.term,
        internal_term(&definition, r#"done{}(\dv{SortS{}}("1"))"#)
    );
    assert_eq!(
        guarded.pattern.constraints,
        vec![obligation],
        "{guarded:#?}"
    );
}

/// `top("initial") => pack(partial("v"))` twice, then `pack(X) => top("done")`: the operand
/// `partial("v")` leaves the term at the second step, so its definedness obligation is no
/// longer entailed by the term and every leaf keeps it.
fn branch_then_discard_definition(second_rule: bool) -> BackendDefinition {
    let second = if second_rule {
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(top{}(\dv{SortS{}}("initial")), \top{SortC{}}()),
                pack{}(partial{}(\dv{SortS{}}("v")))
            ) [label{}("right")]
            "#
    } else {
        ""
    };
    definition(&format!(
        r#"
            symbol top{{}}(SortS{{}}) : SortC{{}} [constructor{{}}()]
            symbol pack{{}}(SortS{{}}) : SortC{{}} [constructor{{}}()]
            symbol partial{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(top{{}}(\dv{{SortS{{}}}}("initial")), \top{{SortC{{}}}}()),
                pack{{}}(partial{{}}(\dv{{SortS{{}}}}("v")))
            ) [label{{}}("left")]
            {second}
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(pack{{}}(X:SortS{{}}), \top{{SortC{{}}}}()),
                top{{}}(\dv{{SortS{{}}}}("done"))
            ) [label{{}}("unpack")]
            "#
    ))
}

#[test]
fn a_discarded_operand_keeps_its_definedness_obligation_at_every_leaf() {
    for second_rule in [false, true] {
        let definition = branch_then_discard_definition(second_rule);
        let initial = Pattern {
            term: internal_term(&definition, r#"top{}(\dv{SortS{}}("initial"))"#),
            constraints: Vec::new(),
        };
        let obligation = Predicate::Ceil(internal_term(
            &definition,
            r#"partial{}(\dv{SortS{}}("v"))"#,
        ));

        let explored = execute(&definition, initial.clone(), ExecutionOptions::default());
        assert!(!explored.leaves.is_empty());
        // Where the obligation fails, the step is undefined, but without a solver nothing shows
        // that such instances exist: one leaf on the initial state, whether one rule or both are
        // undefined there, ends `Indeterminate` for the missing solver, naming the first rule,
        // never `Trivial`.
        let (undecided, explored_leaves): (Vec<_>, Vec<_>) = explored
            .leaves
            .iter()
            .partition(|leaf| matches!(leaf.halt_reason, HaltReason::Indeterminate(_)));
        let rules = undecided
            .iter()
            .map(|leaf| match &leaf.halt_reason {
                HaltReason::Indeterminate(IndeterminateReason::Smt {
                    rule_id,
                    error: SmtError::Unavailable,
                }) => rule_id.as_str(),
                other => panic!("{other:#?}"),
            })
            .collect::<Vec<_>>();
        assert_eq!(rules, ["left"], "{explored:#?}");
        assert!(
            !explored
                .leaves
                .iter()
                .any(|leaf| matches!(leaf.halt_reason, HaltReason::Trivial { .. })),
            "{explored:#?}"
        );
        for leaf in undecided {
            assert_eq!(leaf.pattern.term, initial.term);
            assert_eq!(
                leaf.pattern.constraints,
                vec![Predicate::Not(Arc::new(obligation.clone()))],
                "{leaf:#?}"
            );
        }
        assert!(!explored_leaves.is_empty());
        for leaf in explored_leaves {
            assert!(matches!(leaf.halt_reason, HaltReason::Stuck), "{leaf:#?}");
            assert_eq!(
                leaf.pattern.term,
                internal_term(&definition, r#"top{}(\dv{SortS{}}("done"))"#)
            );
            assert_eq!(
                leaf.pattern.constraints,
                vec![obligation.clone()],
                "{leaf:#?}"
            );
        }

        if !second_rule {
            continue;
        }
        // Stopped at the branch, each payload is `pack(partial("v"))`, whose constructor
        // context entails the obligation: the payload carries no conjunct and loses nothing.
        let stopped = execute(
            &definition,
            initial,
            ExecutionOptions {
                branch_mode: ExecutionBranchMode::StopAtBranch,
                ..ExecutionOptions::default()
            },
        );
        let [.., leaf] = stopped.leaves.as_slice() else {
            panic!("expected a branch leaf, found {:?}", stopped.leaves);
        };
        assert_eq!(
            stopped.leaves.len(),
            2,
            "the step's one undefined step precedes the branch"
        );
        let HaltReason::Branch {
            branches,
            remainder,
            ..
        } = &leaf.halt_reason
        else {
            panic!("expected a branch leaf, found {:?}", leaf.halt_reason);
        };
        assert!(remainder.is_none());
        assert_eq!(branches.len(), 2, "{branches:#?}");
        for applied in branches {
            assert_eq!(
                applied.pattern.term,
                internal_term(&definition, r#"pack{}(partial{}(\dv{SortS{}}("v")))"#)
            );
            assert_eq!(applied.pattern.constraints, Vec::new(), "{applied:#?}");
        }
    }
}

/// Rules that consume a Boolean subterm of the subject by a literal pattern position: `foo(false)`,
/// `goo(true)`, and the control `hoo(V)` that binds it. `pb` and `pi` are partial functions with
/// no equation, so neither is shown defined anywhere.
fn consumed_boolean_definition() -> BackendDefinition {
    definition(
        r#"
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.and")]
            hooked-symbol orBool{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.or")]
            hooked-symbol notBool{}(SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.not")]
            hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
            hooked-symbol ite{}(SortBool{}, SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("KEQUAL.ite")]
            symbol pb{}(SortS{}) : SortBool{} [function{}()]
            symbol pi{}(SortS{}) : SortInt{} [function{}()]
            symbol foo{}(SortBool{}) : SortC{} [constructor{}()]
            symbol goo{}(SortBool{}) : SortC{} [constructor{}()]
            symbol hoo{}(SortBool{}) : SortC{} [constructor{}()]
            symbol bar{}() : SortC{} [constructor{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(foo{}(\dv{SortBool{}}("false")), \top{SortC{}}()),
                bar{}()
            ) [label{}("foo")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(goo{}(\dv{SortBool{}}("true")), \top{SortC{}}()),
                bar{}()
            ) [label{}("goo")]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(hoo{}(V:SortBool{}), \top{SortC{}}()),
                bar{}()
            ) [label{}("hoo")]
        "#,
    )
}

/// The subjects of [`consumed_boolean_definition`] whose step consumes a partial subterm
/// through a condition over its operands, each with the partial subterms the step consumes.
fn consumed_boolean_cases() -> Vec<(&'static str, &'static str, Vec<&'static str>)> {
    vec![
        (
            "equality decided false",
            r#"foo{}(eqInt{}(pi{}(X:SortS{}), \dv{SortInt{}}("3")))"#,
            vec!["pi{}(X:SortS{})"],
        ),
        (
            "equality decided true",
            r#"goo{}(eqInt{}(pi{}(X:SortS{}), pi{}(Y:SortS{})))"#,
            vec!["pi{}(X:SortS{})", "pi{}(Y:SortS{})"],
        ),
        (
            "conditional with a partial untaken operand",
            r#"foo{}(ite{}(B:SortBool{}, \dv{SortBool{}}("false"), pb{}(X:SortS{})))"#,
            vec!["pb{}(X:SortS{})"],
        ),
        (
            "negation decided true",
            r#"goo{}(notBool{}(pb{}(X:SortS{})))"#,
            vec!["pb{}(X:SortS{})"],
        ),
        (
            "disjunction decided false",
            r#"foo{}(orBool{}(pb{}(X:SortS{}), B:SortBool{}))"#,
            vec!["pb{}(X:SortS{})"],
        ),
        (
            "conjunction decided false",
            r#"foo{}(andBool{}(pb{}(X:SortS{}), B:SortBool{}))"#,
            vec!["pb{}(X:SortS{})"],
        ),
        (
            "disjunction decided true",
            r#"goo{}(orBool{}(pb{}(X:SortS{}), B:SortBool{}))"#,
            vec!["pb{}(X:SortS{})"],
        ),
        (
            "control: a variable binds the subterm",
            r#"hoo{}(pb{}(X:SortS{}))"#,
            vec!["pb{}(X:SortS{})"],
        ),
    ]
}

/// Whether `constraints` state the definedness of `term`: a top-level `\ceil` or deferred
/// definedness atom of it, a conjunct of a top-level conjunction included.
fn states_definedness(constraints: &[Predicate], term: &Term) -> bool {
    let mut pending = constraints.iter().collect::<Vec<_>>();
    while let Some(predicate) = pending.pop() {
        match predicate {
            Predicate::And(members) => pending.extend(members.iter()),
            Predicate::Ceil(atom) | Predicate::Defined(atom) if atom == term => return true,
            _ => {}
        }
    }
    false
}

/// A step is a transition: its successor denotes only states reached from defined instances of
/// its subject. Where a step consumes a subject subterm `u` by a condition over its operands (an
/// equality's operands, a conditional's condition and taken operand, a Boolean connective's
/// operands), the successor `bar()` no longer holds `u`, so its constraints are the only place
/// that can keep the instances where `u` is undefined out, and they must state `\ceil(u)`:
/// `\not(u = 3)`, `u1 = u2`, `B` (for the conditional's untaken operand) and `\not(u)` each also
/// hold where `u` is undefined. That holds of the step on its own (the public step, which decides
/// nothing of the subject's definedness) and of an execution that does not assume its initial
/// configuration defined. The control binds `u` to a variable, whose definedness the step states.
#[test]
fn a_successor_states_the_definedness_of_a_partial_subterm_its_step_consumed() {
    let definition = consumed_boolean_definition();
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let bar = internal_term(&definition, "bar{}()");
    let mut failures = Vec::new();
    for (label, subject, consumed) in consumed_boolean_cases() {
        let consumed = consumed
            .into_iter()
            .map(|term| internal_term(&definition, term))
            .collect::<Vec<_>>();
        let initial = Pattern {
            term: internal_term(&definition, subject),
            constraints: Vec::new(),
        };
        let successors = match rewrite_step_with_solver(
            &definition,
            &initial,
            &mut FreshCounter::default(),
            &solver,
        ) {
            RewriteResult::Finished(applied) => vec![applied.pattern],
            RewriteResult::Branch { branches, .. } => branches
                .into_iter()
                .map(|applied| applied.pattern)
                .collect(),
            other => {
                failures.push(format!("{label}: the step has no successor: {other:#?}"));
                continue;
            }
        };
        let execution = execute_with_solver(
            &definition,
            initial.clone(),
            ExecutionOptions::default(),
            &solver,
        );
        let leaves = execution
            .leaves
            .iter()
            .filter(|leaf| leaf.pattern.term == bar)
            .map(|leaf| leaf.pattern.clone())
            .collect::<Vec<_>>();
        for (route, patterns) in [("step", successors), ("execution", leaves)] {
            if !patterns.iter().any(|pattern| pattern.term == bar) {
                failures.push(format!(
                    "{label}: the {route} reaches no bar(): {patterns:#?}"
                ));
            }
            for pattern in patterns.iter().filter(|pattern| pattern.term == bar) {
                for term in &consumed {
                    if !states_definedness(&pattern.constraints, term) {
                        failures.push(format!(
                            "{label}: a {route} successor does not state the definedness of {term:?}: {:#?}",
                            pattern.constraints
                        ));
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

/// The text of the instance-step tests (kk:t493 + a8 option 3): `f` a declared function, `u` a
/// symbol neither constructor nor function (an uninterpreted head, as a kompile overload
/// production), `g` a constructor; `rules` one rewrite axiom per entry, `(left, requires,
/// right, attributes)`, `requires` a predicate of sort `SortS` or `None`.
fn instance_step_definition(rules: &[(&str, Option<&str>, &str, &str)]) -> BackendDefinition {
    let mut sentences = String::from(
        r#"
            sort SortS{} []
            symbol a{}() : SortS{} [constructor{}(), functional{}()]
            symbol c{}() : SortS{} [constructor{}(), functional{}()]
            symbol d{}() : SortS{} [constructor{}(), functional{}()]
            symbol b{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
            symbol g{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
            symbol f{}(SortS{}) : SortS{} [function{}(), functional{}(), no-evaluators{}()]
            symbol u{}(SortS{}) : SortS{} [functional{}(), injective{}()]
"#,
    );
    for (left, requires, right, attributes) in rules {
        let requires = requires.unwrap_or(r"\top{SortS{}}()");
        sentences.push_str(&format!(
            "            axiom{{}} \\rewrites{{SortS{{}}}}(\\and{{SortS{{}}}}({left}, {requires}), {right}) [{attributes}]\n"
        ));
    }
    let source = format!("[]\nmodule MAIN\n{sentences}\nendmodule []\n");
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// The leaves of an execution of `definition` from `initial`, exploring every path or stopping
/// at branches.
fn instance_step_leaves(
    definition: &BackendDefinition,
    initial: &str,
    branch_mode: ExecutionBranchMode,
) -> Vec<ExecutionLeaf> {
    execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            branch_mode,
            ..ExecutionOptions::default()
        },
        &NoSolver,
    )
    .leaves
}

/// Whether `leaf` ends undecided naming the missing injectivity of `head` for `rule_id`.
fn names_missing_injectivity(leaf: &ExecutionLeaf, rule_id: &str, head: &str) -> bool {
    matches!(
        &leaf.halt_reason,
        HaltReason::Indeterminate(IndeterminateReason::UnstatedFact {
            rule_id: named,
            fact: MissingFact::Injectivity(symbol),
        }) if named == rule_id && symbol.to_string() == head
    )
}

/// kk:t493 + a8 option 3: `f(X) => b(X)` from `f(a)`, `f` a declared function or an uninterpreted
/// head, applies by the instance `X = a`, which is a step whatever `f` is, so the run reaches
/// `b(a)`. Without `f`'s injectivity other arguments may give `f(a)` too, so `b(a)` is not shown
/// to be every successor: beside it the run ends `f(a)` as an `Indeterminate` leaf naming the
/// missing fact (`MissingFact::Injectivity(f)`). Contrast: through the constructor-rooted
/// `g(X) => b(X)` from `g(a)`, `X = a` is the only binding, and `b(a)` is the one leaf, with
/// nothing open.
#[test]
fn a_rule_at_a_non_free_head_steps_by_its_instance_beside_an_open_alternative() {
    for head in ["f", "u"] {
        let definition = instance_step_definition(&[(
            &format!("{head}{{}}(X:SortS{{}})"),
            None,
            "b{}(X:SortS{})",
            r#"UNIQUE'Unds'ID{}("instance-step")"#,
        )]);
        let initial = format!("{head}{{}}(a{{}}())");
        let leaves = instance_step_leaves(&definition, &initial, ExecutionBranchMode::ExploreAll);
        assert_eq!(leaves.len(), 2, "{head}: {leaves:#?}");
        let successor = leaves
            .iter()
            .find(|leaf| leaf.pattern.term == internal_term(&definition, "b{}(a{}())"))
            .unwrap_or_else(|| panic!("{head}: the instance's successor is a leaf: {leaves:#?}"));
        assert!(
            matches!(successor.halt_reason, HaltReason::Stuck),
            "{head}: {successor:#?}"
        );
        let open = leaves
            .iter()
            .find(|leaf| leaf.pattern.term == internal_term(&definition, &initial))
            .unwrap_or_else(|| panic!("{head}: the open alternative is a leaf: {leaves:#?}"));
        assert!(
            names_missing_injectivity(open, "instance-step", head),
            "{head}: {open:#?}"
        );
    }

    let definition = instance_step_definition(&[(
        "g{}(X:SortS{})",
        None,
        "b{}(X:SortS{})",
        r#"UNIQUE'Unds'ID{}("constructor-step")"#,
    )]);
    let exact = instance_step_leaves(&definition, "g{}(a{}())", ExecutionBranchMode::ExploreAll);
    assert!(
        matches!(
            exact.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, "b{}(a{}())")
                && matches!(leaf.halt_reason, HaltReason::Stuck)
        ),
        "{exact:#?}"
    );
}

/// An instance at a non-free head differs from another only in the variables of its pattern that
/// another instance may bind otherwise. `f(X) => d()` reads no such variable: every instance from
/// `f(a)` gives `d()`, so `d()` is every successor, and the run ends there with nothing open, at a
/// declared function and at an uninterpreted head alike. `f(\and(a, X)) => b(X)` binds `X` to
/// `a` at every instance (one binding it otherwise gives the conjunction no value), so `b(a)` is
/// every successor too. Contrast: `f(X) => b(X)` reads `X`, and leaves `f(a)` open
/// (`a_rule_at_a_non_free_head_steps_by_its_instance_beside_an_open_alternative`). Such an
/// instance also refutes: a `requires` reading no variable another instance binds otherwise,
/// false at it, hands the subject to a lower priority.
#[test]
fn an_instance_step_reading_no_variable_another_instance_binds_is_every_successor() {
    for head in ["f", "u"] {
        for (left, right, successor) in [
            (format!("{head}{{}}(X:SortS{{}})"), "d{}()", "d{}()"),
            (
                format!("{head}{{}}(\\and{{SortS{{}}}}(a{{}}(), X:SortS{{}}))"),
                "b{}(X:SortS{})",
                "b{}(a{}())",
            ),
        ] {
            let definition = instance_step_definition(&[(
                &left,
                None,
                right,
                r#"UNIQUE'Unds'ID{}("exact-instance-step")"#,
            )]);
            let initial = format!("{head}{{}}(a{{}}())");
            let leaves =
                instance_step_leaves(&definition, &initial, ExecutionBranchMode::ExploreAll);
            assert!(
                matches!(
                    leaves.as_slice(),
                    [leaf] if leaf.pattern.term == internal_term(&definition, successor)
                        && matches!(leaf.halt_reason, HaltReason::Stuck)
                ),
                "{left}: {leaves:#?}"
            );
        }
        // A `requires` that reads no such variable is false at every instance once it is false
        // at this one: the higher rule `f(\and(a, X)) => b(X) requires X = c` is refuted at
        // `f(a)`, as every instance binds `X` to `a`, so the lower `f(Y) => d()` takes it, and
        // `d()` is the one leaf. Contrast: `a_requires_false_at_an_instance_decides_no_priority`,
        // whose `requires` reads an `X` another instance may bind otherwise.
        let definition = instance_step_definition(&[
            (
                &format!("{head}{{}}(\\and{{SortS{{}}}}(a{{}}(), X:SortS{{}}))"),
                Some(r"\equals{SortS{}, SortS{}}(X:SortS{}, c{}())"),
                "b{}(X:SortS{})",
                r#"UNIQUE'Unds'ID{}("exact-instance-high"), priority{}("40")"#,
            ),
            (
                &format!("{head}{{}}(Y:SortS{{}})"),
                None,
                "d{}()",
                r#"UNIQUE'Unds'ID{}("exact-instance-low"), priority{}("60")"#,
            ),
        ]);
        let initial = format!("{head}{{}}(a{{}}())");
        let leaves = instance_step_leaves(&definition, &initial, ExecutionBranchMode::ExploreAll);
        assert!(
            matches!(
                leaves.as_slice(),
                [leaf] if leaf.pattern.term == internal_term(&definition, "d{}()")
                    && matches!(leaf.halt_reason, HaltReason::Stuck)
            ),
            "{head}: {leaves:#?}"
        );
    }
}

/// kk:t493 + a8 option 3: `f(X) => b(X) requires X = c` from `f(a)`: the instance `X = a` fails
/// the `requires`, but that refutes this instance only; another argument with `f`'s value at `a`
/// may satisfy it. So `f(a)` is not stuck: the run ends it undecided, naming `f`'s injectivity.
/// Contrast: the constructor-rooted `g(X) => b(X) requires X = c` leaves `g(a)` stuck.
#[test]
fn a_requires_false_at_an_instance_refutes_nothing() {
    let requires = r"\equals{SortS{}, SortS{}}(X:SortS{}, c{}())";
    let definition = instance_step_definition(&[(
        "f{}(X:SortS{})",
        Some(requires),
        "b{}(X:SortS{})",
        r#"UNIQUE'Unds'ID{}("instance-requires")"#,
    )]);
    let leaves = instance_step_leaves(&definition, "f{}(a{}())", ExecutionBranchMode::ExploreAll);
    assert!(
        matches!(
            leaves.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, "f{}(a{}())")
                && names_missing_injectivity(leaf, "instance-requires", "f")
        ),
        "{leaves:#?}"
    );

    let definition = instance_step_definition(&[(
        "g{}(X:SortS{})",
        Some(requires),
        "b{}(X:SortS{})",
        r#"UNIQUE'Unds'ID{}("constructor-requires")"#,
    )]);
    let stuck = instance_step_leaves(&definition, "g{}(a{}())", ExecutionBranchMode::ExploreAll);
    assert!(
        matches!(
            stuck.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, "g{}(a{}())")
                && matches!(leaf.halt_reason, HaltReason::Stuck)
        ),
        "{stuck:#?}"
    );
}

/// kk:t493 + a8 option 3, a priority decision: `f(X) => b(X) requires X = c` above
/// `f(Y) => d()`. The higher rule's instance `X = a` fails its `requires`, which does not show
/// that no instance of it applies at `f(a)`, so the lower rule is not reached as decided: `d()`
/// is no successor, and the run ends `f(a)` undecided.
#[test]
fn a_requires_false_at_an_instance_decides_no_priority() {
    let definition = instance_step_definition(&[
        (
            "f{}(X:SortS{})",
            Some(r"\equals{SortS{}, SortS{}}(X:SortS{}, c{}())"),
            "b{}(X:SortS{})",
            r#"UNIQUE'Unds'ID{}("instance-high"), priority{}("40")"#,
        ),
        (
            "f{}(Y:SortS{})",
            None,
            "d{}()",
            r#"UNIQUE'Unds'ID{}("instance-low"), priority{}("60")"#,
        ),
    ]);
    let leaves = instance_step_leaves(&definition, "f{}(a{}())", ExecutionBranchMode::ExploreAll);
    assert!(
        leaves
            .iter()
            .all(|leaf| leaf.pattern.term != internal_term(&definition, "d{}()")),
        "{leaves:#?}"
    );
    assert!(
        matches!(
            leaves.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, "f{}(a{}())")
                && names_missing_injectivity(leaf, "instance-high", "f")
        ),
        "{leaves:#?}"
    );
}

/// Stopping at branches, the step from `f(a)` through `f(X) => b(X)` is no branch point: its
/// open alternative stands for further successors of the same subject, so the run goes on to
/// `b(a)` and ends the alternative as the `Indeterminate` leaf an exploring run ends it with,
/// as a step through a left-side set variable does (rewrite-free-set-variable).
#[test]
fn stopping_at_branches_an_instance_step_goes_on_beside_its_open_alternative() {
    let definition = instance_step_definition(&[(
        "f{}(X:SortS{})",
        None,
        "b{}(X:SortS{})",
        r#"UNIQUE'Unds'ID{}("instance-step")"#,
    )]);
    let stopping =
        instance_step_leaves(&definition, "f{}(a{}())", ExecutionBranchMode::StopAtBranch);
    let [open, path] = stopping.as_slice() else {
        panic!("an open leaf and the path's leaf: {stopping:#?}");
    };
    assert_eq!(
        open.pattern.term,
        internal_term(&definition, "f{}(a{}())"),
        "{stopping:#?}"
    );
    assert!(
        names_missing_injectivity(open, "instance-step", "f"),
        "{open:#?}"
    );
    assert_eq!(
        path.pattern.term,
        internal_term(&definition, "b{}(a{}())"),
        "{stopping:#?}"
    );
    assert!(matches!(path.halt_reason, HaltReason::Stuck), "{path:#?}");
}

/// kk:t493 + a8 option 3, a priority decision under a satisfiable `requires`: `h(X) => b(X)
/// requires X = c` (priority 40) above `h(Y) => d()` (priority 60), from the symbolic `h(Z)`,
/// by the all-successors step and the sequential one. At the constructor `g` the higher rule's
/// match `X = Z` is the only one, so where `Z = c` fails no instance of it applies, and the
/// lower rule takes exactly that remainder: `d()` is a successor, and nothing is left open. At
/// the declared function `f` the match is one instance: where `Z = c` fails, another argument
/// with `f`'s value at `Z` may satisfy the `requires`, and the higher rule then blocks the lower
/// one there. So the remainder is not shown to be the lower rule's: `d()` is no successor, and
/// the remainder `f(Z)` is undecided, naming `f`'s missing injectivity.
#[test]
fn an_instance_group_hands_no_remainder_to_a_lower_priority() {
    let solver = FixedSolver {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    };
    let requires = r"\equals{SortS{}, SortS{}}(X:SortS{}, c{}())";
    for head in ["g", "f"] {
        let definition = instance_step_definition(&[
            (
                &format!("{head}{{}}(X:SortS{{}})"),
                Some(requires),
                "b{}(X:SortS{})",
                r#"UNIQUE'Unds'ID{}("instance-high"), priority{}("40")"#,
            ),
            (
                &format!("{head}{{}}(Y:SortS{{}})"),
                None,
                "d{}()",
                r#"UNIQUE'Unds'ID{}("instance-low"), priority{}("60")"#,
            ),
        ]);
        let subject = Pattern {
            term: internal_term(&definition, &format!("{head}{{}}(Z:SortS{{}})")),
            constraints: Vec::new(),
        };
        let lower = internal_term(&definition, "d{}()");
        for (mode, result) in [
            (
                "all",
                rewrite_step_with_solver(
                    &definition,
                    &subject,
                    &mut FreshCounter::default(),
                    &solver,
                ),
            ),
            (
                "sequential",
                rewrite_step_sequential_with_solver(
                    &definition,
                    &subject,
                    &mut FreshCounter::default(),
                    &solver,
                ),
            ),
        ] {
            let RewriteResult::Branch {
                branches,
                remainder,
                ..
            } = &result
            else {
                panic!("{head}, {mode}: the step branches: {result:#?}");
            };
            assert!(
                branches
                    .iter()
                    .any(|applied| applied.unique_id == "instance-high"),
                "{head}, {mode}: {result:#?}"
            );
            let reaches_lower = branches.iter().any(|applied| applied.pattern.term == lower);
            if head == "g" {
                assert!(reaches_lower, "{head}, {mode}: {result:#?}");
                assert!(
                    remainder
                        .as_ref()
                        .is_none_or(|remainder| remainder.indeterminate.is_none()),
                    "{head}, {mode}: {result:#?}"
                );
            } else {
                assert!(!reaches_lower, "{head}, {mode}: {result:#?}");
                let remainder = remainder
                    .as_ref()
                    .unwrap_or_else(|| panic!("{head}, {mode}: a remainder: {result:#?}"));
                assert_eq!(remainder.pattern.term, subject.term, "{head}, {mode}");
                assert!(
                    matches!(
                        &remainder.indeterminate,
                        Some(UndecidedStep::Indeterminate(IndeterminateReason::UnstatedFact {
                            rule_id,
                            fact: MissingFact::Injectivity(symbol),
                        })) if rule_id == "instance-high" && symbol.to_string() == "f"
                    ),
                    "{head}, {mode}: {result:#?}"
                );
            }
        }
    }
}

/// The text of the collection instance tests: a map of `SortKey` keys to `SortS` values, `f` a
/// declared function and `g` a constructor, and the one rewrite axiom
/// `mapState(K |-> head(X) REST) => picked(X)`, `requires` a predicate of sort `SortState` or
/// `None`. The left-hand side's key is a variable, so against a map of two entries the matcher
/// leaves the pair to the collection solver, which tries each entry.
fn instance_map_definition(head: &str, requires: Option<&str>) -> BackendDefinition {
    let requires = requires.unwrap_or(r"\top{SortState{}}()");
    let source = format!(
        r#"[]
        module MAIN
            sort SortKey{{}} [hasDomainValues{{}}()]
            sort SortS{{}} []
            hooked-sort SortMap{{}}
                [hook{{}}("MAP.Map"), unit{{}}(mapUnit{{}}()), element{{}}(mapItem{{}}()), concat{{}}(mapConcat{{}}())]
            sort SortState{{}} []
            hooked-symbol mapUnit{{}}() : SortMap{{}} [function{{}}(), total{{}}(), hook{{}}("MAP.unit")]
            hooked-symbol mapItem{{}}(SortKey{{}}, SortS{{}}) : SortMap{{}} [function{{}}(), total{{}}(), hook{{}}("MAP.element")]
            hooked-symbol mapConcat{{}}(SortMap{{}}, SortMap{{}}) : SortMap{{}} [function{{}}(), hook{{}}("MAP.concat"), assoc{{}}(), comm{{}}()]
            symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
            symbol c{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
            symbol d{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
            symbol g{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol f{{}}(SortS{{}}) : SortS{{}} [function{{}}(), functional{{}}(), no-evaluators{{}}()]
            symbol mapState{{}}(SortMap{{}}) : SortState{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol picked{{}}(SortS{{}}) : SortState{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            axiom{{}} \rewrites{{SortState{{}}}}(
                \and{{SortState{{}}}}(
                    mapState{{}}(mapConcat{{}}(mapItem{{}}(K:SortKey{{}}, {head}{{}}(X:SortS{{}})), REST:SortMap{{}})),
                    {requires}
                ),
                picked{{}}(X:SortS{{}})
            ) [UNIQUE'Unds'ID{{}}("map-instance")]
        endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// The map `k1 |-> head(a) k2 |-> head(c)` in `mapState`.
fn instance_map_subject(head: &str) -> String {
    format!(
        r#"mapState{{}}(mapConcat{{}}(mapItem{{}}(\dv{{SortKey{{}}}}("k1"), {head}{{}}(a{{}}())), mapItem{{}}(\dv{{SortKey{{}}}}("k2"), {head}{{}}(c{{}}()))))"#
    )
}

/// Whether `leaf` ends undecided because the solver could not decide a condition of `rule_id`.
fn undecided_by_the_solver(leaf: &ExecutionLeaf, rule_id: &str) -> bool {
    matches!(
        &leaf.halt_reason,
        HaltReason::Indeterminate(IndeterminateReason::Smt { rule_id: named, .. })
            if named == rule_id
    )
}

/// Rule application narrows its collection pairs, and narrowing answers a pair at a non-free
/// head exactly, so no instance is taken: the rule `mapState(K |-> f(X) REST) => picked(X)`
/// against `k1 |-> f(a) k2 |-> f(c)` keeps each entry's `f(X) = f(a)` and `f(X) = f(c)` as the
/// condition of its solution, `X` unbound, a condition equivalent to the pair that decomposes
/// nothing and so needs no injectivity. The step rests on that condition, which without a solver
/// is undecided: the run ends the subject as one leaf undecided by the solver, reaching no
/// `picked(a)` by an instance and naming no missing injectivity. Contrast: through the
/// constructor `g`, `X = a` and `X = c` are forced, and `picked(a)` and `picked(c)` are the only
/// leaves, with nothing open.
#[test]
fn a_collection_pair_at_a_non_free_head_keeps_its_exact_condition_under_narrowing() {
    let definition = instance_map_definition("f", None);
    let initial = instance_map_subject("f");
    let leaves = instance_step_leaves(&definition, &initial, ExecutionBranchMode::ExploreAll);
    assert!(
        matches!(
            leaves.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, &initial)
                && undecided_by_the_solver(leaf, "map-instance")
        ),
        "{leaves:#?}"
    );

    let definition = instance_map_definition("g", None);
    let exact = instance_step_leaves(
        &definition,
        &instance_map_subject("g"),
        ExecutionBranchMode::ExploreAll,
    );
    assert_eq!(exact.len(), 2, "{exact:#?}");
    for successor in ["picked{}(a{}())", "picked{}(c{}())"] {
        assert!(
            exact.iter().any(|leaf| {
                leaf.pattern.term == internal_term(&definition, successor)
                    && matches!(leaf.halt_reason, HaltReason::Stuck)
            }),
            "{successor}: {exact:#?}"
        );
    }
}

/// `mapState(K |-> f(X) REST) => picked(X) requires X = d` against `k1 |-> f(a) k2 |-> f(c)`:
/// narrowing keeps each entry's `f(X) = f(a)` as an exact condition with `X` unbound, and
/// `X = d` beside it is refuted only where `f(d)` differs from `f(a)` and from `f(c)`, which
/// nothing states, so the subject is not stuck: the run ends it undecided by the solver. Contrast:
/// through the constructor `g` no entry's value can equal `g(d)`, and the subject is stuck.
#[test]
fn a_requires_false_at_every_collection_instance_refutes_nothing() {
    let requires = r"\equals{SortS{}, SortState{}}(X:SortS{}, d{}())";
    let definition = instance_map_definition("f", Some(requires));
    let initial = instance_map_subject("f");
    let leaves = instance_step_leaves(&definition, &initial, ExecutionBranchMode::ExploreAll);
    assert!(
        matches!(
            leaves.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, &initial)
                && undecided_by_the_solver(leaf, "map-instance")
        ),
        "{leaves:#?}"
    );

    let definition = instance_map_definition("g", Some(requires));
    let initial = instance_map_subject("g");
    let stuck = instance_step_leaves(&definition, &initial, ExecutionBranchMode::ExploreAll);
    assert!(
        matches!(
            stuck.as_slice(),
            [leaf] if leaf.pattern.term == internal_term(&definition, &initial)
                && matches!(leaf.halt_reason, HaltReason::Stuck)
        ),
        "{stuck:#?}"
    );
}
