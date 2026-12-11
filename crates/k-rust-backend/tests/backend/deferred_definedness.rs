//! The definedness of an operand that `#if`, `andThenBool` or `orElseBool` never evaluates is a
//! deferred atom (`Predicate::Defined`), decided only by bounded steps that evaluate no part of
//! it: folding by builtin hooks on literals, a ceil equation whose condition that folding
//! decides, the key condition of a collection of literal keys, and one equation step selected
//! by matching alone, whose instance's atoms are decided in turn within a step budget; and,
//! where those leave a ground subject open, an evaluation of it isolated from the work, which
//! establishes the atom only where it reaches a defined value. The tests decide atoms through
//! the predicate simplifier, which is the only place that decides them, and read its work
//! counters: no equation attempt and no round of term simplification (the isolated evaluation
//! counts none).

use k_rust_backend::{
    definition::{BackendDefinition, DefinitionError},
    matching::{MatchMode, MatchResult, UndecidedReason, match_terms_in_definition},
    open_point::{OpenPoint, OpenPoints, ReadingMode, ReadingScope, read_outside_scopes},
    rewrite::{ExecutionOptions, HaltReason, Pattern, execute},
    rule::{AxiomError, Predicate},
    simplify::SimplificationOptions,
    smt::NoSolver,
    term::Term,
};
use k_rust_kore::{
    kore::parser::parse_definition,
    measure::{Counter, snapshot},
};
use std::sync::Arc;

use crate::support::{
    internal_term, unstopped::simplify_predicate_with_solver, with_constructor_axioms,
};

/// `loopi() = loopi() +Int 1`, `f(X) = X +Int 1`, `two(X) = once(X)`, `once(X) = X`,
/// `up(X) = up(X +Int 1)` and `fan(X) = fan(X +Int 1) +Int fan(X +Int 2)`; the
/// partial hooked `lookup` (`MAP.lookup`) without an equation; the partial hooked `tdiv` with the
/// ceil equation `⌈tdiv(I1, I2)⌉ = (I2 =/=Int 0)`; over `Nat`,
/// `h(g(z)) = z` above `h(_) = \bottom [owise]`, with `g(s(X)) = z`, and `p(z) = z` above
/// `p(_) = \bottom [owise]`.
fn definition() -> BackendDefinition {
    let equation = |head: &str, sort: &str, pattern: &str, right: &str, attributes: &str| {
        format!(
            r"axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \and{{R}}(\in{{{sort}, R}}(X0:{sort}, {pattern}), \top{{R}}())), \equals{{{sort}, R}}({head}{{}}(X0:{sort}), \and{{{sort}}}({right}, \top{{{sort}}}()))) [{attributes}]"
        )
    };
    let nullary = r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \top{R}()), \equals{SortInt{}, R}(loopi{}(), \and{SortInt{}}(plus{}(loopi{}(), \dv{SortInt{}}("1")), \top{SortInt{}}()))) [label{}("loop")]"#;
    let source = format!(
        r#"[] module MAIN
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            sort SortKItem{{}} []
            hooked-sort SortMap{{}}
                [hook{{}}("MAP.Map"), unit{{}}(mapUnit{{}}()), element{{}}(mapItem{{}}()), concat{{}}(mapConcat{{}}())]
            hooked-symbol mapUnit{{}}() : SortMap{{}} [function{{}}(), total{{}}(), hook{{}}("MAP.unit")]
            hooked-symbol mapItem{{}}(SortInt{{}}, SortInt{{}}) : SortMap{{}}
                [function{{}}(), total{{}}(), hook{{}}("MAP.element")]
            hooked-symbol mapConcat{{}}(SortMap{{}}, SortMap{{}}) : SortMap{{}}
                [function{{}}(), hook{{}}("MAP.concat"), assoc{{}}(), comm{{}}()]
            hooked-symbol lookup{{}}(SortMap{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), hook{{}}("MAP.lookup")]
            hooked-symbol plus{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
            hooked-symbol tdiv{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), hook{{}}("INT.tdiv"), smt-hook{{}}("div")]
            hooked-symbol neInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.ne"), smt-hook{{}}("distinct")]
            symbol loopi{{}}() : SortInt{{}} [function{{}}()]
            symbol f{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
            symbol two{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
            symbol once{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
            symbol up{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
            symbol fan{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
            sort SortNat{{}} []
            symbol z{{}}() : SortNat{{}} [constructor{{}}(), functional{{}}()]
            symbol s{{}}(SortNat{{}}) : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol g{{}}(SortNat{{}}) : SortNat{{}} [function{{}}()]
            symbol h{{}}(SortNat{{}}) : SortNat{{}} [function{{}}()]
            symbol p{{}}(SortNat{{}}) : SortNat{{}} [function{{}}()]
            hooked-symbol ite{{}}(SortBool{{}}, SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("KEQUAL.ite")]
            hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
            symbol imp{{}}() : SortInt{{}} [function{{}}(), total{{}}(), impure{{}}()]
            symbol one{{}}() : SortInt{{}} [function{{}}(), total{{}}()]
            sort SortState{{}} []
            symbol hold{{}}(SortInt{{}}) : SortState{{}} [constructor{{}}()]
            {nullary}
            axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \top{{R}}()), \equals{{SortInt{{}}, R}}(imp{{}}(), \and{{SortInt{{}}}}(\dv{{SortInt{{}}}}("1"), \top{{SortInt{{}}}}()))) [label{{}}("imp")]
            axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \top{{R}}()), \equals{{SortInt{{}}, R}}(one{{}}(), \and{{SortInt{{}}}}(\dv{{SortInt{{}}}}("1"), \top{{SortInt{{}}}}()))) [label{{}}("one")]
            {}
            {}
            {}
            {}
            {}
            {}
            {}
            {}
            {}
            {}
            axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{R, R}}(
                \ceil{{SortInt{{}}, R}}(tdiv{{}}(I1:SortInt{{}}, I2:SortInt{{}})),
                \and{{R}}(
                    \equals{{SortBool{{}}, R}}(neInt{{}}(I2:SortInt{{}}, \dv{{SortInt{{}}}}("0")), \dv{{SortBool{{}}}}("true")),
                    \top{{R}}())))
                [label{{}}("ceil-div"), simplification{{}}()]
        endmodule []"#,
        equation(
            "f",
            "SortInt{}",
            "VarX:SortInt{}",
            r#"plus{}(VarX:SortInt{}, \dv{SortInt{}}("1"))"#,
            r#"label{}("f")"#
        ),
        equation(
            "two",
            "SortInt{}",
            "VarX:SortInt{}",
            "once{}(VarX:SortInt{})",
            r#"label{}("two")"#
        ),
        equation(
            "once",
            "SortInt{}",
            "VarX:SortInt{}",
            "VarX:SortInt{}",
            r#"label{}("once")"#
        ),
        equation(
            "g",
            "SortNat{}",
            "s{}(VarX:SortNat{})",
            "z{}()",
            r#"label{}("g")"#
        ),
        equation("h", "SortNat{}", "g{}(z{}())", "z{}()", r#"label{}("h")"#),
        equation(
            "h",
            "SortNat{}",
            "VarY:SortNat{}",
            r"\bottom{SortNat{}}()",
            r#"label{}("h-owise"), owise{}()"#
        ),
        equation("p", "SortNat{}", "z{}()", "z{}()", r#"label{}("p")"#),
        equation(
            "up",
            "SortInt{}",
            "VarX:SortInt{}",
            r#"up{}(plus{}(VarX:SortInt{}, \dv{SortInt{}}("1")))"#,
            r#"label{}("up")"#
        ),
        equation(
            "fan",
            "SortInt{}",
            "VarX:SortInt{}",
            r#"plus{}(fan{}(plus{}(VarX:SortInt{}, \dv{SortInt{}}("1"))), fan{}(plus{}(VarX:SortInt{}, \dv{SortInt{}}("2"))))"#,
            r#"label{}("fan")"#
        ),
        equation(
            "p",
            "SortNat{}",
            "VarY:SortNat{}",
            r"\bottom{SortNat{}}()",
            r#"label{}("p-owise"), owise{}()"#
        ),
    );
    // kompile's no-confusion and injectivity sentences for `z`, `s` and `hold`: `p(z) = z` fails
    // on `p(s(z))` by the written `z` against `s` (outside a run, a refutation on
    // `constructor{}()` alone withholds, kk:t396-ctor-attribute-alone).
    let syntax = with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
}

/// The predicate simplifier's decision of `Defined(subject)`, and whether it applied an
/// equation or simplified a term on the way.
fn decide(definition: &BackendDefinition, subject: &str) -> (Predicate, bool) {
    let atom = Predicate::Defined(internal_term(definition, subject));
    let before = snapshot();
    let decided = simplify_predicate_with_solver(
        definition,
        &atom,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap_or_else(|error| panic!("{subject}: {error:?}"));
    let work = snapshot().delta(&before);
    let evaluated =
        work.get(Counter::SimplifyEquationAttempts) > 0 || work.get(Counter::SimplifyRounds) > 0;
    (decided, evaluated)
}

/// [`decide`] in no reading scope, for a caller that gives the readings work there took with
/// its answer (`open_point::read_outside_scopes`), and those readings.
fn decide_collected(
    definition: &BackendDefinition,
    subject: &str,
) -> (Predicate, bool, Vec<(&'static str, &'static str)>) {
    let ((decided, evaluated), readings) = read_outside_scopes(|| decide(definition, subject));
    let readings = readings
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect();
    (decided, evaluated, readings)
}

fn defined(definition: &BackendDefinition, subject: &str) -> Predicate {
    Predicate::Defined(internal_term(definition, subject))
}

const LOOPI: &str = "loopi{}()";

#[test]
fn deciding_a_deferred_atom_applies_no_definition_equation() {
    // The subjects of the atoms an `#if` with a diverging discarded operand states: none is
    // evaluated, and each stays open, since only `loopi`'s equation could decide it.
    let definition = definition();
    let map = format!(
        r#"mapConcat{{}}(mapItem{{}}({LOOPI}, \dv{{SortInt{{}}}}("1")), mapItem{{}}(\dv{{SortInt{{}}}}("2"), \dv{{SortInt{{}}}}("2")))"#
    );
    for subject in [
        LOOPI.to_owned(),
        format!(r#"tdiv{{}}(\dv{{SortInt{{}}}}("1"), {LOOPI})"#),
        map,
    ] {
        let (decided, evaluated) = decide(&definition, &subject);
        assert_eq!(decided, defined(&definition, &subject), "{subject}");
        assert!(!evaluated, "{subject}");
    }
}

#[test]
fn one_equation_step_whose_instance_is_defined_establishes_a_deferred_atom() {
    // `f(-1) = -1 +Int 1` is an instance of an axiom whose right-hand side is defined, so
    // `f(-1)` is; `two(-1) = once(-1)` states `two(-1)`'s definedness by `once(-1)`'s, which a
    // second step shows defined. Neither is evaluated.
    let definition = definition();
    let (decided, evaluated) = decide(&definition, r#"f{}(\dv{SortInt{}}("-1"))"#);
    assert_eq!(decided, Predicate::True);
    assert!(!evaluated);
    let (decided, evaluated) = decide(&definition, r#"two{}(\dv{SortInt{}}("-1"))"#);
    assert_eq!(decided, Predicate::True);
    assert!(!evaluated);
}

#[test]
fn the_steps_one_deferred_atom_leads_to_share_one_budget() {
    // `loopi() = loopi() +Int 1` states `loopi()`'s definedness by its own, which decides
    // nothing. `up(X) = up(X +Int 1)` and `fan(X) = fan(X +Int 1) +Int fan(X +Int 2)` lead to
    // steps without end, the second to twice as many at each level: the steps share one budget,
    // so each atom is given up within it and stays open as it was, and nothing is evaluated.
    let definition = definition();
    for subject in [
        LOOPI,
        r#"up{}(\dv{SortInt{}}("0"))"#,
        r#"fan{}(\dv{SortInt{}}("0"))"#,
    ] {
        let (decided, evaluated) = decide(&definition, subject);
        assert_eq!(decided, defined(&definition, subject), "{subject}");
        assert!(!evaluated, "{subject}");
    }
}

#[test]
fn a_ceil_equation_decides_a_deferred_atom_only_by_folding_its_condition() {
    // `⌈tdiv(I1, I2)⌉ = (I2 =/=Int 0)`: the condition folds to `true` at `I2 = 2` and to `false`
    // at `I2 = 0`, whatever `I1`; at `I2 = two(-1)` it needs two equation steps, so over a
    // variable `I1` the atom stays open although `two(-1)` is `-1`. Ground, the subject is
    // evaluated (`simplify::ground_value_defined`) to the value `-1`, which establishes it.
    let definition = definition();
    let (decided, evaluated) = decide(&definition, r#"tdiv{}(X:SortInt{}, \dv{SortInt{}}("2"))"#);
    assert_eq!(decided, Predicate::True);
    assert!(!evaluated);
    let (decided, _) = decide(&definition, r#"tdiv{}(X:SortInt{}, \dv{SortInt{}}("0"))"#);
    assert_eq!(decided, Predicate::False);
    let subject = r#"tdiv{}(X:SortInt{}, two{}(\dv{SortInt{}}("-1")))"#;
    let (decided, evaluated) = decide(&definition, subject);
    assert_eq!(decided, defined(&definition, subject));
    assert!(!evaluated);
    let ground = r#"tdiv{}(\dv{SortInt{}}("1"), two{}(\dv{SortInt{}}("-1")))"#;
    assert_eq!(decide(&definition, ground).0, Predicate::True);
    // Builtin hooks fold a subject on literals first: `1 /Int 0` is undefined.
    let (decided, _) = decide(
        &definition,
        r#"tdiv{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("0"))"#,
    );
    assert_eq!(decided, Predicate::False);
}

#[test]
fn a_ceil_equation_over_hook_arithmetic_states_its_condition() {
    // D2': over variables, literals and pure total hooks the instance of the ceil equation is
    // stated in place of the opaque atom, so the solver reads `Y =/=Int 0` (simplified to
    // `\\not(Y = 0)`) itself.
    let definition = definition();
    let (decided, evaluated) = decide(&definition, "tdiv{}(X:SortInt{}, Y:SortInt{})");
    assert_eq!(
        decided,
        Predicate::Not(Arc::new(Predicate::Equals(
            internal_term(&definition, "Y:SortInt{}"),
            internal_term(&definition, r#"\dv{SortInt{}}("0")"#),
        )))
    );
    // The stated condition is an ordinary predicate, simplified by its hooks.
    let _ = evaluated;
    // An argument that is not hook arithmetic keeps the atom.
    let subject = "tdiv{}(X:SortInt{}, two{}(Y:SortInt{}))";
    let (decided, _) = decide(&definition, subject);
    assert_eq!(decided, defined(&definition, subject));
}

#[test]
fn one_equation_step_gives_a_ground_argument_its_value() {
    // `f(-1) = -1 +Int 1` folds to `0` by hooks: one equation step on literal arguments, whose
    // right-hand side is decided by hooks alone, gives `f(-1)` its value, so `1 /Int f(-1)` is
    // `1 /Int 0`, undefined, and `1 /Int f(1)` is defined. `two(-1) = once(-1)` takes a second
    // step and gives no value. No step evaluates anything else.
    let definition = definition();
    let (decided, evaluated) = decide(
        &definition,
        r#"tdiv{}(\dv{SortInt{}}("1"), f{}(\dv{SortInt{}}("-1")))"#,
    );
    assert_eq!(decided, Predicate::False);
    assert!(!evaluated);
    let (decided, _) = decide(
        &definition,
        r#"tdiv{}(\dv{SortInt{}}("1"), f{}(\dv{SortInt{}}("1")))"#,
    );
    assert_eq!(decided, Predicate::True);
}

#[test]
fn a_map_of_distinct_literal_keys_establishes_only_its_own_key_condition() {
    // Distinct literal keys and no rest: the map's own condition holds; its values' atoms are
    // stated beside it. A rest may hold a key, so a map with one stays open.
    let definition = definition();
    let closed = format!(
        r#"mapConcat{{}}(mapItem{{}}(\dv{{SortInt{{}}}}("1"), {LOOPI}), mapItem{{}}(\dv{{SortInt{{}}}}("2"), \dv{{SortInt{{}}}}("3")))"#
    );
    let (decided, evaluated) = decide(&definition, &closed);
    assert_eq!(decided, Predicate::True);
    assert!(!evaluated);
    let open = r#"mapConcat{}(mapItem{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")), M:SortMap{})"#;
    let (decided, _) = decide(&definition, open);
    assert_eq!(decided, defined(&definition, open));
}

#[test]
fn a_hook_on_a_ground_collection_decides_a_deferred_atom() {
    // `MAP.lookup` reads its arguments only, so on a closed map of literals it decides the atom
    // without an equation: a key the map binds is defined, one it does not bind is not. An
    // argument that is not ground and constructor-like gives the hook nothing to read: a map
    // with a rest, and a map whose value `loopi()` only its equation could reduce, leave the
    // atom open, and `loopi()` is not evaluated.
    //
    // The map's sort is the text's own, keyed at `Int` (kind `Other`): `MAP.lookup` there rests
    // on `hook-carries` at hook-at-declared-sort (kk:t207-hook-result-sort (7)). Outside every
    // reading scope there is no strict run, and where the caller gives the readings the work
    // took with its answer the point is read as a default-mode run reads it (a8's ruling (3),
    // 2026-12-04): decided, `hook-carries` recorded. A caller that collects no readings would
    // show the decision without its condition (a8 Q-C3), so there the point is withheld and the
    // atom stays as it is (a8's ruling (b)); the two differ only in the collection.
    let hook_carries = ("hook-at-declared-sort", "hook-carries");
    let definition = definition();
    let map = r#"mapConcat{}(mapItem{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("10")), mapItem{}(\dv{SortInt{}}("3"), \dv{SortInt{}}("30")))"#;
    let bound = format!(r#"lookup{{}}({map}, \dv{{SortInt{{}}}}("3"))"#);
    let (decided, evaluated, readings) = decide_collected(&definition, &bound);
    assert_eq!(decided, Predicate::True);
    assert!(!evaluated);
    assert!(readings.contains(&hook_carries), "{readings:?}");
    let (decided, evaluated, readings) = decide_collected(
        &definition,
        &format!(r#"lookup{{}}({map}, \dv{{SortInt{{}}}}("2"))"#),
    );
    assert_eq!(decided, Predicate::False);
    assert!(!evaluated);
    assert!(readings.contains(&hook_carries), "{readings:?}");
    let (decided, _) = decide(&definition, &bound);
    assert_eq!(decided, defined(&definition, &bound));
    // No cache serves either answer to the other: collected again, it is decided and recorded.
    let (decided, _, readings) = decide_collected(&definition, &bound);
    assert_eq!(decided, Predicate::True);
    assert!(readings.contains(&hook_carries), "{readings:?}");
    // A default-mode run decides the same and records the reading, and a strict run stops there.
    let (decided, readings, opened) = decide_in(&definition, &bound, ReadingMode::Default);
    assert_eq!((decided, opened), (Some(Predicate::True), None));
    assert!(
        readings.contains(&("hook-at-declared-sort", "hook-carries")),
        "{readings:?}"
    );
    let (_, _, opened) = decide_in(&definition, &bound, ReadingMode::Strict);
    assert_eq!(opened, Some(OpenPoint::HOOK_AT_DECLARED_SORT.into()));
    // The key is folded first: `1 +Int 2` is `3`.
    let (decided, evaluated, readings) = decide_collected(
        &definition,
        &format!(
            r#"lookup{{}}({map}, plus{{}}(\dv{{SortInt{{}}}}("1"), \dv{{SortInt{{}}}}("2")))"#
        ),
    );
    assert_eq!(decided, Predicate::True);
    assert!(!evaluated);
    assert!(readings.contains(&hook_carries), "{readings:?}");
    for subject in [
        r#"lookup{}(mapConcat{}(mapItem{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("10")), M:SortMap{}), \dv{SortInt{}}("3"))"#.to_owned(),
        format!(r#"lookup{{}}(mapItem{{}}(\dv{{SortInt{{}}}}("1"), {LOOPI}), \dv{{SortInt{{}}}}("1"))"#),
    ] {
        let (decided, evaluated) = decide(&definition, &subject);
        assert_eq!(decided, defined(&definition, &subject), "{subject}");
        assert!(!evaluated, "{subject}");
    }
}

#[test]
fn one_equation_step_does_not_refute_through_an_unevaluated_argument_below_a_function_pattern() {
    // `p(z) = z` fails to match `p(s(z))` on every instance, so the `owise` equation, whose
    // right-hand side is `\bottom`, applies there. `h(g(z)) = z` has a function below its root:
    // its match against `h(g(s(z)))` fails too, comparing `z` with `s(z)`, but `g(s(z))` is `z`
    // under `g`'s equation, so the failure refutes only the syntax of an unevaluated argument,
    // and the atom stays open.
    let definition = definition();
    let (decided, evaluated) = decide(&definition, "p{}(s{}(z{}()))");
    assert_eq!(decided, Predicate::False);
    assert!(!evaluated);
    let subject = "h{}(g{}(s{}(z{}())))";
    let (decided, evaluated) = decide(&definition, subject);
    assert_eq!(decided, defined(&definition, subject));
    assert!(!evaluated);
}

/// The one leaf of running `state` under `constraints` for at most `depth` steps.
fn run(
    definition: &BackendDefinition,
    state: &str,
    constraints: Vec<Predicate>,
    depth: u64,
) -> (Term, Vec<Predicate>, HaltReason) {
    let result = execute(
        definition,
        Pattern {
            term: internal_term(definition, state),
            constraints,
        },
        ExecutionOptions {
            max_depth: depth,
            ..ExecutionOptions::default()
        },
    );
    let [leaf] = result.leaves.as_slice() else {
        panic!("{state}: {:?}", result.leaves);
    };
    (
        leaf.pattern.term.clone(),
        leaf.pattern.constraints.clone(),
        leaf.halt_reason.clone(),
    )
}

#[test]
fn a_resumed_state_reads_a_ceil_as_the_deferred_atoms_of_its_subject() {
    // A run reports a deferred atom as `\ceil(t)`, and a state given back to execution reads it
    // as the atoms of `t`: here the map's own condition, which its literal keys establish, and
    // `loopi()`'s, which stays a sibling and is never evaluated.
    let definition = definition();
    let map = format!(
        r#"mapConcat{{}}(mapItem{{}}(\dv{{SortInt{{}}}}("1"), {LOOPI}), mapItem{{}}(\dv{{SortInt{{}}}}("2"), \dv{{SortInt{{}}}}("3")))"#
    );
    let (_, constraints, _) = run(
        &definition,
        r#"hold{}(\dv{SortInt{}}("0"))"#,
        vec![Predicate::Ceil(internal_term(&definition, &map))],
        1,
    );
    assert_eq!(constraints, [defined(&definition, LOOPI)]);
}

#[test]
fn a_resumed_ceil_stays_open_where_an_ordinary_one_is_evaluated() {
    // The cost of reading a resumed `\ceil` as deferred: `\ceil(X /Int two(3))` stays open in
    // the resumed state, since the steps of a deferred atom take no value of `two(3)` (that is
    // a second step on the first one's result) and the subject is not ground, so it is not
    // evaluated either, where the ordinary `\ceil` is decided by evaluating `two(3)` to `3`.
    // Ground, `\ceil(1 /Int two(3))` is established in the resumed state too, by the value its
    // evaluation reaches (`simplify::ground_value_defined`).
    let definition = definition();
    let ground = r#"tdiv{}(\dv{SortInt{}}("1"), two{}(\dv{SortInt{}}("3")))"#;
    let (_, constraints, _) = run(
        &definition,
        r#"hold{}(\dv{SortInt{}}("0"))"#,
        vec![Predicate::Ceil(internal_term(&definition, ground))],
        1,
    );
    assert_eq!(constraints, []);
    let two = r#"tdiv{}(X:SortInt{}, two{}(\dv{SortInt{}}("3")))"#;
    let (_, constraints, _) = run(
        &definition,
        r#"hold{}(\dv{SortInt{}}("0"))"#,
        vec![Predicate::Ceil(internal_term(&definition, two))],
        1,
    );
    assert_eq!(constraints, [defined(&definition, two)]);
    let ordinary = simplify_predicate_with_solver(
        &definition,
        &Predicate::Ceil(internal_term(&definition, two)),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();
    assert_eq!(ordinary, Predicate::True);
}

/// The constraints `source` simplifies under.
fn constraints_of(definition: &BackendDefinition, source: &str) -> Vec<Predicate> {
    crate::support::unstopped::simplify(
        definition,
        &internal_term(definition, source),
        SimplificationOptions::default(),
    )
    .unwrap_or_else(|error| panic!("{source}: {error:?}"))
    .constraints()
    .to_vec()
}

#[test]
fn an_evaluated_operand_is_a_fact_only_when_it_holds_no_impure_application() {
    // The deciding operand `one() ==Int two(1)` is evaluated, so the discarded `two(1)`, one of
    // its subterms, is defined wherever the result is, and no obligation is stated. With `imp()`
    // (declared `impure`) in the deciding operand, the operand is no such fact: the discarded
    // `two(1)` keeps its deferred atom.
    let definition = definition();
    let pure = r#"ite{}(eqInt{}(one{}(), two{}(\dv{SortInt{}}("1"))), \dv{SortInt{}}("1"), two{}(\dv{SortInt{}}("1")))"#;
    assert_eq!(constraints_of(&definition, pure), []);
    let impure = r#"ite{}(eqInt{}(imp{}(), two{}(\dv{SortInt{}}("1"))), \dv{SortInt{}}("1"), two{}(\dv{SortInt{}}("1")))"#;
    assert_eq!(
        constraints_of(&definition, impure),
        [defined(&definition, r#"two{}(\dv{SortInt{}}("1"))"#)]
    );
}

#[test]
fn a_nested_conditional_states_its_discarded_atoms_once() {
    // The outer conditional's discarded `two(2)` is a subterm of its selected operand, the inner
    // conditional, so the outer omits it; the inner conditional discards the same `two(2)` and
    // states its atom, which the result keeps.
    let definition = definition();
    let nested = r#"ite{}(\dv{SortBool{}}("true"), ite{}(\dv{SortBool{}}("true"), \dv{SortInt{}}("1"), two{}(\dv{SortInt{}}("2"))), two{}(\dv{SortInt{}}("2")))"#;
    assert_eq!(
        constraints_of(&definition, nested),
        [defined(&definition, r#"two{}(\dv{SortInt{}}("2"))"#)]
    );
}

#[test]
fn a_discarded_term_conjunction_states_its_own_definedness() {
    // `X /\ 0` is defined exactly where `X` is 0: its sides are defined everywhere, so their
    // atoms are not its definedness. Every application is strict, so wherever the conjunction
    // stands in the discarded operand (bare, under the total `+Int`, under `==Int` in a nested
    // conditional's condition) the operand owes the conjunction's own atom; under the partial
    // `tdiv` it owes `tdiv`'s atom and the conjunction's.
    let definition = definition();
    let conjunction = r#"\and{SortInt{}}(X:SortInt{}, \dv{SortInt{}}("0"))"#;
    let discarding = |operand: String| {
        format!(r#"ite{{}}(\dv{{SortBool{{}}}}("true"), \dv{{SortInt{{}}}}("1"), {operand})"#)
    };
    for operand in [
        conjunction.to_owned(),
        format!(r#"plus{{}}({conjunction}, \dv{{SortInt{{}}}}("1"))"#),
        format!(
            r#"ite{{}}(eqInt{{}}({conjunction}, \dv{{SortInt{{}}}}("1")), \dv{{SortInt{{}}}}("1"), \dv{{SortInt{{}}}}("2"))"#
        ),
    ] {
        assert_eq!(
            constraints_of(&definition, &discarding(operand.clone())),
            [defined(&definition, conjunction)],
            "{operand}"
        );
    }
    let partial = format!(r#"tdiv{{}}(\dv{{SortInt{{}}}}("1"), {conjunction})"#);
    assert_eq!(
        constraints_of(&definition, &discarding(partial.clone())),
        [
            defined(&definition, &partial),
            defined(&definition, conjunction)
        ]
    );
}

/// A request's constraints are admitted with the definedness of their atoms stated (`Admitted`).
/// When that definedness depends on an impure application in an operand a conditional does not
/// evaluate (here `1 /Int imp()`, discarded or not by `#if X ==Int 0`), no equivalent predicate
/// states it without performing the effect, and a constraint must not hold the application, so
/// the request is refused with a typed error rather than read as written. The same request over
/// the pure `two(1)` is admitted, its discarded operand's definedness stated as a deferred atom.
#[test]
fn a_request_whose_definedness_depends_on_an_impure_application_is_refused() {
    use k_rust_backend::definition::{DefinitionError, UnstatedDefinedness};
    use k_rust_kore::kore::parser::parse_pattern;

    let definition = definition();
    let request = |divisor: &str| {
        parse_pattern(&format!(
            r#"\and{{SortState{{}}}}(hold{{}}(X:SortInt{{}}), \equals{{SortInt{{}}, SortState{{}}}}(ite{{}}(eqInt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("0")), \dv{{SortInt{{}}}}("1"), tdiv{{}}(\dv{{SortInt{{}}}}("1"), {divisor})), \dv{{SortInt{{}}}}("1")))"#
        ))
        .unwrap()
    };
    let impure = request("imp{}()");
    let refused = definition
        .admit_unverified(&impure, &[])
        .internalize_pattern();
    assert!(
        matches!(
            refused,
            Err(DefinitionError::UnstatedDefinedness(
                UnstatedDefinedness::Impure { .. }
            ))
        ),
        "{refused:?}"
    );
    // GAP K18: a binding `Y = t` states `t`'s definedness itself, so none is hoisted beside it,
    // but one whose definedness depends on the impure application is refused all the same.
    let binding = parse_pattern(
        r#"\and{SortState{}}(hold{}(X:SortInt{}), \equals{SortInt{}, SortState{}}(Y:SortInt{}, ite{}(eqInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \dv{SortInt{}}("1"), tdiv{}(\dv{SortInt{}}("1"), imp{}()))))"#,
    )
    .unwrap();
    let refused = definition
        .admit_unverified(&binding, &[])
        .internalize_pattern();
    assert!(
        matches!(
            refused,
            Err(DefinitionError::UnstatedDefinedness(
                UnstatedDefinedness::Impure { .. }
            ))
        ),
        "{refused:?}"
    );
    let pure = request(r#"two{}(\dv{SortInt{}}("1"))"#);
    let admitted = definition
        .admit_unverified(&pure, &[])
        .internalize_pattern()
        .expect("a pure discarded operand is stated");
    let atom = defined(
        &definition,
        r#"tdiv{}(\dv{SortInt{}}("1"), two{}(\dv{SortInt{}}("1")))"#,
    );
    assert!(
        admitted.constraints.contains(&atom),
        "{:?}",
        admitted.constraints
    );
}

/// A `SET.Set` of `KItem`s, with `SortS`'s constructors `a`, `b` and `box(Int)` declared
/// `constructor{}()` alone (no one-value sentence), the functions `fn(S)` and `fnInt(Int)`
/// without an equation, and the hookless token sort `SortKey`, each injected into `KItem`. A
/// hand-written text: no sentence states the constructors' no confusion.
fn set_definition() -> BackendDefinition {
    set_definition_with("")
}

/// [`set_definition`] with the sentences kompile writes, tagged `constructor{}()`, for the no
/// confusion of `a` and `box` (form F2) and `box`'s injectivity (form F3).
fn kompiled_set_definition() -> BackendDefinition {
    set_definition_with(
        r"axiom{R} \not{SortS{}}(\and{SortS{}}(a{}(), box{}(X0:SortInt{}))) [constructor{}()]
          axiom{R} \implies{SortS{}}(\and{SortS{}}(box{}(X0:SortInt{}), box{}(Y0:SortInt{})), box{}(\and{SortInt{}}(X0:SortInt{}, Y0:SortInt{}))) [constructor{}()]",
    )
}

fn set_definition_with(sentences: &str) -> BackendDefinition {
    try_set_definition_with(sentences).expect("the definition internalizes")
}

/// The source of [`set_definition_with`].
fn set_source_with(sentences: &str) -> String {
    let subsort = |sort: &str| {
        format!(
            r"axiom{{R}} \exists{{R}}(Value:SortKItem{{}}, \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{{sort}, SortKItem{{}}}}(From:{sort}))) [subsort{{{sort}, SortKItem{{}}}}()]"
        )
    };
    format!(
        r#"[] module MAIN
            sort SortKItem{{}} []
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            sort SortKey{{}} [hasDomainValues{{}}()]
            sort SortS{{}} []
            symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
            {}
            {}
            {}
            symbol a{{}}() : SortS{{}} [constructor{{}}()]
            symbol b{{}}() : SortS{{}} [constructor{{}}()]
            symbol box{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}()]
            symbol fn{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
            symbol fnInt{{}}(SortInt{{}}) : SortS{{}} [function{{}}()]
            hooked-sort SortSet{{}}
                [hook{{}}("SET.Set"), unit{{}}(Lbl'Stop'Set{{}}()), element{{}}(LblSetItem{{}}()),
                 concat{{}}(Lbl'Unds'Set'Unds'{{}}())]
            hooked-symbol Lbl'Stop'Set{{}}() : SortSet{{}} [function{{}}(), total{{}}(), hook{{}}("SET.unit")]
            hooked-symbol LblSetItem{{}}(SortKItem{{}}) : SortSet{{}}
                [function{{}}(), total{{}}(), hook{{}}("SET.element")]
            hooked-symbol Lbl'Unds'Set'Unds'{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}}
                [function{{}}(), hook{{}}("SET.concat"), assoc{{}}(), comm{{}}(), idem{{}}()]
            {}
        endmodule []"#,
        subsort("SortInt{}"),
        subsort("SortKey{}"),
        subsort("SortS{}"),
        sentences,
    )
}

/// The set literal of `items`, each a `SortS` term injected into `KItem`.
fn set_of(items: &[&str]) -> String {
    items
        .iter()
        .map(|item| format!("LblSetItem{{}}(inj{{SortS{{}}, SortKItem{{}}}}({item}))"))
        .reduce(|left, right| format!("Lbl'Unds'Set'Unds'{{}}({left}, {right})"))
        .expect("a set of at least one item")
}

/// The predicate simplifier's decision of `Defined(subject)` in a scope of `mode` (`None` where
/// the simplification failed, as at a strict stop), with the readings it recorded and the point
/// it stopped at.
fn decide_in(
    definition: &BackendDefinition,
    subject: &str,
    mode: ReadingMode,
) -> (
    Option<Predicate>,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
) {
    let atom = Predicate::Defined(internal_term(definition, subject));
    let scope = ReadingScope::enter(mode);
    let decided = simplify_predicate_with_solver(
        definition,
        &atom,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .ok();
    let readings = scope
        .readings()
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect();
    (decided, readings, scope.opened())
}

const CONSTRUCTORS_UNLESS_EQUATED: (&str, &str) = (
    "constructor-attribute-meaning",
    "constructors-unless-equated",
);
const ONE_VALUE: (&str, &str) = ("constructor-term-value-count", "one-value");

/// D3 at a set literal whose elements are not domain values (ruling a8): elements apart by a
/// clash of free constructors (`a` against `box(1)`, two skeletons, so the set is not
/// `ceil_free` by construction) establish its own condition. No sentence of the theory equates
/// an `a`-term with a `box`-term, so kk:t396-ctor-attribute-alone (4) states their distinctness
/// under every reading ("Where no sentence stands against it, it holds"): the set is defined in
/// either mode, reading nothing. The contrasts where a sentence stands against it are
/// [`a_constructor_equated_with_a_variable_asks_and_one_heading_an_equation_is_not_apart`].
#[test]
fn a_set_of_elements_apart_by_free_constructors_reads_nothing() {
    let definition = set_definition();
    let subject = set_of(&["a{}()", r#"box{}(\dv{SortInt{}}("1"))"#]);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            decide_in(&definition, &subject, mode),
            (Some(Predicate::True), vec![], None),
            "{mode:?}"
        );
    }
}

/// The text of [`set_definition`] with `sentences` beside it, or the load's refusal.
fn try_set_definition_with(sentences: &str) -> Result<BackendDefinition, DefinitionError> {
    let syntax = parse_definition(&set_source_with(sentences)).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN")
}

/// The set of the test above, `a` beside `box(1)`, in texts that write one equation of `box`'s
/// sort beside it (ruling a8, 2026-12-01). `X = box(0)`, a variable on the left, would speak of
/// `box` against every constructor of `SortS` (kk:t396 (4)), but no spelling of it is a sentence
/// the backend loads: the bare `\equals` is no axiom of a form it classifies, and the equation
/// spelling `\implies(\top, \equals(X, \and(box(0), \top)))` has no application on its left.
/// The text is refused, so nothing is decided of it. Nor does `box(X0) = a`, `box` on the left
/// of a function equation, load: the verifier refuses a constructor heading an equation that
/// carries none of the attributes it exempts (`verify.rs`), so in a text the backend loads such
/// a head (`constructor_equated`) arises only from those attributes' sentences. Its pin under
/// ruling a8 (1) (2026-12-01: as at a `unit{}()` constructor,
/// [`a_set_apart_only_by_an_erratum_no_confusion_reads_constructors_unless_equated`]) is open.
#[test]
fn a_variable_or_constructor_left_side_is_refused_at_load() {
    for variable_left in [
        r#"axiom{R} \equals{SortS{}, R}(X:SortS{}, box{}(\dv{SortInt{}}("0"))) []"#,
        r#"axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(X:SortS{}, \and{SortS{}}(box{}(\dv{SortInt{}}("0")), \top{SortS{}}()))) []"#,
    ] {
        assert!(
            matches!(
                try_set_definition_with(variable_left),
                Err(DefinitionError::Axiom(
                    AxiomError::TheorySentence(_) | AxiomError::MalformedEquation
                ))
            ),
            "{variable_left}"
        );
    }
    let constructor_left = r"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, Y:SortInt{}), \top{R}())), \equals{SortS{}, R}(box{}(X0:SortInt{}), \and{SortS{}}(a{}(), \top{SortS{}}()))) []";
    assert!(matches!(
        try_set_definition_with(constructor_left),
        Err(DefinitionError::Verification(_))
    ));
}

/// One ground constructor term twice, `box(1)`, whose at most one value no sentence states: the
/// set is `\bottom` under kk:t400-ctor-functional's `one-value`, which a default-mode scope
/// records and at which a strict one stops, keeping the atom.
#[test]
fn a_set_of_one_constructor_term_twice_is_bottom_under_one_value() {
    let definition = set_definition();
    let boxed = r#"box{}(\dv{SortInt{}}("1"))"#;
    let subject = set_of(&[boxed, boxed]);
    let (decided, readings, opened) = decide_in(&definition, &subject, ReadingMode::Default);
    assert_eq!(decided, Some(Predicate::False), "{subject}");
    assert!(readings.contains(&ONE_VALUE), "{readings:?}");
    assert_eq!(opened, None);
    let (decided, readings, opened) = decide_in(&definition, &subject, ReadingMode::Strict);
    assert!(
        decided.is_none_or(|decided| decided == defined(&definition, &subject)),
        "strict: {subject}"
    );
    assert_eq!(readings, []);
    assert_eq!(opened, Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into()));
}

/// One hooked domain value twice beside a constructor term (so the elements are not all domain
/// values): a domain value of a hooked sort is one element, so the set is `\bottom` with no
/// reading, in either mode.
#[test]
fn a_set_of_one_hooked_domain_value_twice_is_bottom_with_no_reading() {
    let definition = set_definition();
    let one = r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))"#;
    let item = |item: &str| format!("LblSetItem{{}}({item})");
    let subject = format!(
        "Lbl'Unds'Set'Unds'{{}}({}, Lbl'Unds'Set'Unds'{{}}({}, {}))",
        item(one),
        item(one),
        item("inj{SortS{}, SortKItem{}}(a{}())")
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            decide_in(&definition, &subject, mode),
            (Some(Predicate::False), vec![], None),
            "{mode:?}"
        );
    }
}

/// One `function{}()` application twice at a hooked domain value, `fnInt(1)`: a function has at
/// most one value at each element of its arguments (kk:t244's bound, the attribute's
/// convention), and `1` is one element, so the two items share their element or are both empty
/// (`fnInt` has no equation and may be partial), and either way the set is `\bottom`, with no
/// reading, in either mode.
#[test]
fn a_set_of_one_function_application_twice_is_bottom_with_no_reading() {
    let definition = set_definition();
    let application = r#"fnInt{}(\dv{SortInt{}}("1"))"#;
    let subject = set_of(&[application, application]);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            decide_in(&definition, &subject, mode),
            (Some(Predicate::False), vec![], None),
            "{mode:?}"
        );
    }
}

/// One `function{}()` application twice at a constructor term, `fn(a)`: the function asks
/// nothing of its own, but it has at most one value only at each element of its argument, and
/// `a` is one element only under kk:t400-ctor-functional's `one-value`, which a default-mode
/// scope records for the `\bottom` and at which a strict one stops, keeping the atom.
#[test]
fn a_set_of_one_function_application_twice_at_a_constructor_reads_its_one_value() {
    let definition = set_definition();
    let subject = set_of(&["fn{}(a{}())", "fn{}(a{}())"]);
    let (decided, readings, opened) = decide_in(&definition, &subject, ReadingMode::Default);
    assert_eq!(decided, Some(Predicate::False), "{subject}");
    assert_eq!(readings, [ONE_VALUE]);
    assert_eq!(opened, None);
    let (decided, readings, opened) = decide_in(&definition, &subject, ReadingMode::Strict);
    assert!(
        decided.is_none_or(|decided| decided == defined(&definition, &subject)),
        "strict: {subject}"
    );
    assert_eq!(readings, []);
    assert_eq!(opened, Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into()));
}

/// A constructor term and a function application, `a` and `fn(a)`: no equation states `fn`'s
/// value, so `fn(a)` may denote `a`'s element and the pair is not apart; nor are they one term.
/// The atom stays open, reading nothing.
#[test]
fn a_set_the_criterion_does_not_decide_stays_open() {
    let definition = set_definition();
    let subject = set_of(&["a{}()", "fn{}(a{}())"]);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            decide_in(&definition, &subject, mode),
            (Some(defined(&definition, &subject)), vec![], None),
            "{mode:?}"
        );
    }
}

/// The set literal of `items`, each a `KItem` already.
fn set_of_kitems(items: &[&str]) -> String {
    items
        .iter()
        .map(|item| format!("LblSetItem{{}}({item})"))
        .reduce(|left, right| format!("Lbl'Unds'Set'Unds'{{}}({left}, {right})"))
        .expect("a set of at least one item")
}

const HOOKLESS_DISTINCT_ELEMENTS: (&str, &str) = ("hookless-token-literal", "distinct-elements");

/// Two elements separated only by their injections' sorts, `inj{Int}(1)` and `inj{S}(a)`: no
/// value of `Int` is one of `S`, so the two share no element whatever `a` denotes, and the
/// set's own condition holds without the no confusion of `a`'s `constructor{}()`. The pair
/// holds a free constructor's application, but nothing rests on it: kk:t396's
/// `constructors-unless-equated` is not asked, in either mode.
#[test]
fn a_set_of_elements_apart_by_injection_sorts_alone_reads_nothing() {
    let definition = set_definition();
    let subject = set_of_kitems(&[
        r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))"#,
        "inj{SortS{}, SortKItem{}}(a{}())",
    ]);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            decide_in(&definition, &subject, mode),
            (Some(Predicate::True), vec![], None),
            "{mode:?}"
        );
    }
}

/// `inj{S}(box(1))`, `inj{S}(box(2))` and `inj{Int}(3)`.
fn boxes_beside_an_int() -> String {
    let boxed = |value: &str| {
        format!(r#"inj{{SortS{{}}, SortKItem{{}}}}(box{{}}(\dv{{SortInt{{}}}}("{value}")))"#)
    };
    let (one, two) = (boxed("1"), boxed("2"));
    set_of_kitems(&[
        &one,
        &two,
        r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("3"))"#,
    ])
}

/// `box(1)` and `box(2)` are apart through `box`'s argument, a separation that ends at two
/// domain values but rests on `box`'s injectivity, which in this hand-written text no sentence
/// writes and none stands against: kk:t396 (4) states it under every reading, so the set is
/// defined in either mode, reading nothing. `inj{Int}(3)` is apart from both by its injection's
/// sort alone. The contrast is the same pair under a constructor that carries `unit{}()`,
/// `cell(box(1), b)` against `cell(box(2), b)`: the decomposition of `cell` rests on its
/// injectivity, which the default `constructors-unless-equated` does not state (the unit law
/// heads its left side with `cell`, kk:t396 (11), ruling a8 2026-12-01) and `no-confusion`
/// does. A default-mode scope leaves the set open, recording the reading its answer rests on,
/// and a strict one stops there. (A text equating `box` with a variable, `X = box(0)`, is
/// refused at load: [`a_variable_or_constructor_left_side_is_refused_at_load`].)
#[test]
fn a_set_of_elements_apart_through_a_free_constructor_argument_reads_nothing_unless_equated() {
    let subject = boxes_beside_an_int();
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            decide_in(&set_definition(), &subject, mode),
            (Some(Predicate::True), vec![], None),
            "{mode:?}"
        );
    }
    let definition = unit_cell_definition();
    let celled =
        |value: &str| format!(r#"cell{{}}(box{{}}(\dv{{SortInt{{}}}}("{value}")), b{{}}())"#);
    let subject = set_of(&[&celled("1"), &celled("2")]);
    assert_open_reading_constructors_unless_equated(&definition, &subject);
}

/// [`set_definition`] with `cell(S, S)`, a constructor that carries `unit{}(a())`.
fn unit_cell_definition() -> BackendDefinition {
    set_definition_with(
        "symbol cell{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(a{}())]",
    )
}

/// A pair the default `constructors-unless-equated` states nothing of, while `no-confusion`
/// states it apart: the default leaves `Defined(subject)` open, recording the reading that
/// answer rests on, and a strict scope stops at kk:t396's point.
fn assert_open_reading_constructors_unless_equated(definition: &BackendDefinition, subject: &str) {
    assert_eq!(
        decide_in(definition, subject, ReadingMode::Default),
        (
            Some(defined(definition, subject)),
            vec![CONSTRUCTORS_UNLESS_EQUATED],
            None
        ),
        "default: {subject}"
    );
    let (decided, readings, opened) = decide_in(definition, subject, ReadingMode::Strict);
    assert!(
        decided.is_none_or(|decided| decided == defined(definition, subject)),
        "strict: {subject}"
    );
    assert_eq!(readings, []);
    assert_eq!(
        opened,
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
    );
}

/// Two hookless literals of different texts beside a constructor term: the literals are apart
/// only under kk:t440-hookless-token-dv's sentence (a) (`distinct-elements`), and each is apart
/// from `inj{S}(a)` by its injection's sort. A default-mode scope records the hookless reading
/// alone, no kk:t396 reading; a strict one stops at the hookless point.
#[test]
fn a_set_of_hookless_literals_apart_under_sentence_a_reads_only_that_reading() {
    let definition = set_definition();
    let key =
        |text: &str| format!(r#"inj{{SortKey{{}}, SortKItem{{}}}}(\dv{{SortKey{{}}}}("{text}"))"#);
    let (x, y) = (key("x"), key("y"));
    let subject = set_of_kitems(&[&x, &y, "inj{SortS{}, SortKItem{}}(a{}())"]);
    assert_eq!(
        decide_in(&definition, &subject, ReadingMode::Default),
        (
            Some(Predicate::True),
            vec![HOOKLESS_DISTINCT_ELEMENTS],
            None
        )
    );
    let (decided, readings, opened) = decide_in(&definition, &subject, ReadingMode::Strict);
    assert!(
        decided.is_none_or(|decided| decided == defined(&definition, &subject)),
        "strict: {subject}"
    );
    assert_eq!(readings, []);
    assert_eq!(opened, Some(OpenPoint::HOOKLESS_TOKEN_LITERAL.into()));
}

/// The pairs of the two tests above that rest on `a`'s and `box`'s no confusion (`a` against
/// `box(1)`, and `box(1)` against `box(2)` through `box`'s argument), in a text holding the
/// sentences kompile writes for them, tagged `constructor{}()`: the written F2 and F3 sentences
/// state the apartness, so no reading of kk:t396 is taken, and the set is defined in either
/// mode, recording nothing.
#[test]
fn a_set_of_elements_apart_by_written_no_confusion_sentences_reads_nothing() {
    let definition = kompiled_set_definition();
    for subject in [
        set_of(&["a{}()", r#"box{}(\dv{SortInt{}}("1"))"#]),
        boxes_beside_an_int(),
    ] {
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                decide_in(&definition, &subject, mode),
                (Some(Predicate::True), vec![], None),
                "{mode:?}: {subject}"
            );
        }
    }
}

/// A `unit{}()` constructor without `assoc{}()`, `cell(S, S)` with unit `a`, whose written
/// no confusion against `b` (form F2) is kk:t100-ctor-unit's erratum: the sentence is out of the
/// theory (`k_rust_kore::kore::errata`) and states nothing, so `b` against `cell(b, b)` rests on
/// `constructor{}()` alone. The unit law heads its left side with `cell`, so the default
/// `constructors-unless-equated` states no no confusion of `cell` (kk:t396 (11), ruling a8
/// 2026-12-01) while `no-confusion` does: a default-mode scope leaves the set open, recording
/// the reading, and a strict one stops there. The same holds without the erratum. Every
/// written no-confusion sentence at a `unit{}()` constructor is that erratum, so no text states
/// `cell` apart by a sentence. The contrast is `a` against `box(1)`, two constructors of the
/// same text neither of which carries `unit{}()`: apart reading nothing, in either mode.
#[test]
fn a_set_apart_only_by_an_erratum_no_confusion_reads_constructors_unless_equated() {
    let with_erratum = set_definition_with(
        r"symbol cell{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(a{}())]
          axiom{} \not{SortS{}}(\and{SortS{}}(cell{}(X0:SortS{}, X1:SortS{}), b{}())) [constructor{}()]",
    );
    let subject = set_of(&["b{}()", "cell{}(b{}(), b{}())"]);
    for definition in [&with_erratum, &unit_cell_definition()] {
        assert_open_reading_constructors_unless_equated(definition, &subject);
    }
    let others = set_of(&["a{}()", r#"box{}(\dv{SortInt{}}("1"))"#]);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            decide_in(&unit_cell_definition(), &others, mode),
            (Some(Predicate::True), vec![], None),
            "{mode:?}"
        );
    }
}

/// A `unit{}()` constructor none of whose argument sorts is at or below its result sort, the
/// shape of an optional cell's symbol (`<c> : CCell's children -> CCell`, `unit{}(.CCell)`):
/// `opt : Int -> S` with unit `a`. A unit is an operand that leaves the other operand as it is,
/// so no unit law is well sorted at `opt` and none heads it; its written no-confusion sentences
/// would be kk:t100-ctor-unit's errata, so `opt(1)` against `opt(2)`, apart through `opt`'s
/// argument, rests on the default `constructors-unless-equated` alone: a default-mode scope
/// decides the set defined recording that reading, and a strict one stops at kk:t396's point.
/// The contrast differs only in the argument sort: `wrap : S -> S` with unit `a`, where an
/// operand is of the result's sort, so a law of the declaration's open form (kk:t100-ctor-unit
/// [ruling.kore] (2)) may head it and the default states nothing: the set stays open.
#[test]
fn a_unit_constructor_no_operand_of_which_has_its_sort_rests_on_the_default() {
    let definition = set_definition_with(
        r"symbol opt{}(SortInt{}) : SortS{} [constructor{}(), unit{}(a{}())]
          symbol wrap{}(SortS{}) : SortS{} [constructor{}(), unit{}(a{}())]",
    );
    let opt = |value: &str| format!(r#"opt{{}}(\dv{{SortInt{{}}}}("{value}"))"#);
    let subject = set_of(&[&opt("1"), &opt("2")]);
    assert_eq!(
        decide_in(&definition, &subject, ReadingMode::Default),
        (
            Some(Predicate::True),
            vec![CONSTRUCTORS_UNLESS_EQUATED],
            None
        )
    );
    let (decided, readings, opened) = decide_in(&definition, &subject, ReadingMode::Strict);
    assert!(decided.is_none_or(|decided| decided == defined(&definition, &subject)));
    assert_eq!(readings, []);
    assert_eq!(
        opened,
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
    );
    let wrap = |value: &str| format!(r#"wrap{{}}(box{{}}(\dv{{SortInt{{}}}}("{value}")))"#);
    let wrapped = set_of(&[&wrap("1"), &wrap("2")]);
    assert_open_reading_constructors_unless_equated(&definition, &wrapped);
}

/// A `unit{}()` constructor whose unit's sort is at or below none of its argument sorts, though
/// an argument sort is its result sort: `pair : S, Int -> S` with unit `u : U`, where `U` is
/// below neither `S` nor `Int`. A unit law puts the unit in one argument position and equates
/// the application with the operand in another (KCore, 2026-12-04), so no form of it is well
/// sorted at `pair` and none heads it: `pair(a, 1)` against `pair(a, 2)`, apart through `pair`'s
/// second argument, rests on kk:t396's default `constructors-unless-equated` alone, decided
/// defined in a default-mode scope recording that reading and stopped in a strict one. The
/// contrasts keep the mark: `fit : S, Int -> S` with unit `a`, differing only in the unit, whose
/// sort is the first argument's (a law of the declaration's open form may head it), and
/// `same : S, S -> S` with unit `a`, the form kk:t100-ctor-unit [ruling.kore] (2) gives the law
/// at; the default states nothing there and the sets stay open.
#[test]
fn a_unit_constructor_whose_unit_fits_no_argument_rests_on_the_default() {
    let definition = set_definition_with(
        r"sort SortU{} []
          symbol u{}() : SortU{} [constructor{}()]
          symbol pair{}(SortS{}, SortInt{}) : SortS{} [constructor{}(), unit{}(u{}())]
          symbol fit{}(SortS{}, SortInt{}) : SortS{} [constructor{}(), unit{}(a{}())]
          symbol same{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(a{}())]",
    );
    let pair = |value: &str| format!(r#"pair{{}}(a{{}}(), \dv{{SortInt{{}}}}("{value}"))"#);
    let subject = set_of(&[&pair("1"), &pair("2")]);
    assert_eq!(
        decide_in(&definition, &subject, ReadingMode::Default),
        (
            Some(Predicate::True),
            vec![CONSTRUCTORS_UNLESS_EQUATED],
            None
        )
    );
    let (decided, readings, opened) = decide_in(&definition, &subject, ReadingMode::Strict);
    assert!(decided.is_none_or(|decided| decided == defined(&definition, &subject)));
    assert_eq!(readings, []);
    assert_eq!(
        opened,
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
    );
    let fit = |value: &str| format!(r#"fit{{}}(a{{}}(), \dv{{SortInt{{}}}}("{value}"))"#);
    let fitted = set_of(&[&fit("1"), &fit("2")]);
    assert_open_reading_constructors_unless_equated(&definition, &fitted);
    let same =
        |value: &str| format!(r#"same{{}}(b{{}}(), box{{}}(\dv{{SortInt{{}}}}("{value}")))"#);
    let paired = set_of(&[&same("1"), &same("2")]);
    assert_open_reading_constructors_unless_equated(&definition, &paired);
}

/// The text of [`a_unit_constructor_whose_operand_reaches_an_argument_by_injection`]: `up : U,
/// U -> S` with unit `a : S` and the subsort `S < U`, and `flat : V, V -> S` with unit `a`, `V`
/// unrelated to `S`, with constructors `uBox : Int -> U` and `vBox : Int -> V`.
fn unit_through_injection_definition() -> BackendDefinition {
    set_definition_with(
        r"sort SortU{} []
          sort SortV{} []
          axiom{R} \exists{R}(Value:SortU{}, \equals{SortU{}, R}(Value:SortU{}, inj{SortS{}, SortU{}}(From:SortS{}))) [subsort{SortS{}, SortU{}}()]
          symbol uBox{}(SortInt{}) : SortU{} [constructor{}()]
          symbol vBox{}(SortInt{}) : SortV{} [constructor{}()]
          symbol up{}(SortU{}, SortU{}) : SortS{} [constructor{}(), unit{}(a{}())]
          symbol flat{}(SortV{}, SortV{}) : SortS{} [constructor{}(), unit{}(a{}())]",
    )
}

/// `up(uBox(n), uBox(0))` for `n`.
fn up_of(value: &str) -> String {
    format!(r#"up{{}}(uBox{{}}(\dv{{SortInt{{}}}}("{value}")), uBox{{}}(\dv{{SortInt{{}}}}("0")))"#)
}

/// A `unit{}()` constructor whose argument sorts are above its result sort, `up : U, U -> S` with
/// unit `a : S` and `S < U`: the operand and the unit each reach an argument by injection, so
/// `up(inj{S, U}(K:S), inj{S, U}(a())) = K:S` and its left counterpart are well sorted though not
/// of kk:t100-ctor-unit [ruling.kore] (2)'s form `c : S, S -> S`. That is (2)(ii), open under
/// KK-UNIT-SHAPE (KCore's second read, 2026-12-05): a law may head `up`, and the default states
/// nothing of its no confusion. The contrast is `flat : V, V -> S` with unit `a`, `V` unrelated
/// to `S`, c5152's shape: no argument sort is or is above `S`, no form of the law is well sorted,
/// so (2)(i), the attribute states nothing and the default decides `flat(vBox(1), vBox(0))`
/// against `flat(vBox(2), vBox(0))`, recording `constructors-unless-equated`. `up`'s set stays
/// open in a default-mode scope, recording the reading, as at the other (ii) shapes; a strict
/// one stops at kk:t396's point at both. (Main at 6473de425b decided `up`'s set as `flat`'s, a
/// wrong value: its unit mark asked for an argument sort at or below the result's only.)
#[test]
fn a_unit_constructor_whose_operand_reaches_an_argument_by_injection() {
    let definition = unit_through_injection_definition();
    assert_open_reading_constructors_unless_equated(
        &definition,
        &set_of(&[&up_of("1"), &up_of("2")]),
    );
    let flat = |value: &str| {
        format!(
            r#"flat{{}}(vBox{{}}(\dv{{SortInt{{}}}}("{value}")), vBox{{}}(\dv{{SortInt{{}}}}("0")))"#
        )
    };
    let subject = set_of(&[&flat("1"), &flat("2")]);
    assert_eq!(
        decide_in(&definition, &subject, ReadingMode::Default),
        (
            Some(Predicate::True),
            vec![CONSTRUCTORS_UNLESS_EQUATED],
            None
        )
    );
    let (decided, readings, opened) = decide_in(&definition, &subject, ReadingMode::Strict);
    assert!(decided.is_none_or(|decided| decided == defined(&definition, &subject)));
    assert_eq!(readings, []);
    assert_eq!(
        opened,
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
    );
}

/// A free constructor's application against an injection, `box(1)` against `inj{Key, S}(k)`
/// under a subsort `Key < S`, outside kk:t401-inj-ctor-distinct's convention (no written
/// sentence): kk:t401 and kk:t399 are settled (ruling a8), so the pair reads nothing of kk:t396,
/// in either mode.
#[test]
fn a_set_of_a_constructor_beside_an_injection_reads_nothing() {
    let definition = set_definition_with(
        r"axiom{R} \exists{R}(Value:SortS{}, \equals{SortS{}, R}(Value:SortS{}, inj{SortKey{}, SortS{}}(From:SortKey{}))) [subsort{SortKey{}, SortS{}}()]",
    );
    let subject = set_of(&[
        r#"box{}(\dv{SortInt{}}("1"))"#,
        r#"inj{SortKey{}, SortS{}}(\dv{SortKey{}}("k"))"#,
    ]);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            decide_in(&definition, &subject, mode),
            (Some(Predicate::True), vec![], None),
            "{mode:?}"
        );
    }
}

/// Two applications of one free constructor at different domain values, `box(1)` and `box(2)`:
/// one key header, so `ceil_free` by construction wherever the decomposition of `box` holds in
/// every reading of kk:t396-ctor-attribute-alone. It does where kompile writes F3 for `box`,
/// and where no sentence equates `box` (t396 (4)) without it: the shortcut takes the set in
/// both texts, recording nothing in either mode. The contrast is the cause: the elements
/// `cell(box(1), b)` and `cell(box(2), b)`, `cell` carrying `unit{}()`, are apart only by a
/// decomposition the default `constructors-unless-equated` does not state (t396 (11)), so the
/// shortcut, which cannot ask the reading, declines that set, which stays open after the
/// default records the reading.
#[test]
fn a_set_apart_by_an_unwritten_decomposition_is_not_ceil_free_by_construction() {
    let subject = set_of(&[
        r#"box{}(\dv{SortInt{}}("1"))"#,
        r#"box{}(\dv{SortInt{}}("2"))"#,
    ]);
    for definition in [set_definition(), kompiled_set_definition()] {
        assert!(
            internal_term(&definition, &subject)
                .attributes()
                .ceil_free()
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                decide_in(&definition, &subject, mode),
                (Some(Predicate::True), vec![], None),
                "{mode:?}"
            );
        }
    }
    let unit_cell = unit_cell_definition();
    let celled = set_of(&[
        r#"cell{}(box{}(\dv{SortInt{}}("1")), b{}())"#,
        r#"cell{}(box{}(\dv{SortInt{}}("2")), b{}())"#,
    ]);
    assert!(!internal_term(&unit_cell, &celled).attributes().ceil_free());
    assert_open_reading_constructors_unless_equated(&unit_cell, &celled);
}

/// The matcher in a scope of `mode`, with the readings it recorded and the point it stopped at.
fn match_in(
    definition: &BackendDefinition,
    pattern: &str,
    subject: &str,
    mode: ReadingMode,
) -> (
    MatchResult,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
) {
    let (pattern, subject) = (
        internal_term(definition, pattern),
        internal_term(definition, subject),
    );
    let scope = ReadingScope::enter(mode);
    let result = match_terms_in_definition(MatchMode::Rewrite, definition, &pattern, &subject);
    let readings = scope
        .readings()
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect();
    (result, readings, scope.opened())
}

/// A matcher refutation that rests on a free constructor's no confusion: the clash of `a`
/// against `box(1)`, and the decomposition of `box` above `1` against `2`. No sentence of the
/// text equates `a` or `box`, so both hold in every reading of kk:t396-ctor-attribute-alone
/// (t396 (4)): the refutation reads nothing in either mode, without kompile's written F2 and
/// F3 sentences as with them. The contrast is the cause: where the clash or the decomposition
/// is of `cell`, a constructor carrying `unit{}()`, the default `constructors-unless-equated`
/// states neither (t396 (11), ruling a8), so the match is undecided after a default scope
/// records that reading, and a strict scope stops there.
#[test]
fn a_matcher_refutation_by_an_unwritten_no_confusion_reads_constructors_unless_equated() {
    let pairs = [
        ("a{}()", r#"box{}(\dv{SortInt{}}("1"))"#),
        (
            r#"box{}(\dv{SortInt{}}("1"))"#,
            r#"box{}(\dv{SortInt{}}("2"))"#,
        ),
    ];
    for definition in [set_definition(), kompiled_set_definition()] {
        for (pattern, subject) in pairs {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let (result, readings, opened) = match_in(&definition, pattern, subject, mode);
                assert!(
                    matches!(result, MatchResult::Failed(_)),
                    "{mode:?} {pattern}: {result:?}"
                );
                assert_eq!((readings, opened), (vec![], None), "{mode:?} {pattern}");
            }
        }
    }
    let unit_cell = unit_cell_definition();
    let cell_pairs = [
        (
            "b{}()",
            r#"cell{}(box{}(\dv{SortInt{}}("1")), box{}(\dv{SortInt{}}("1")))"#,
        ),
        (
            r#"cell{}(box{}(\dv{SortInt{}}("1")), b{}())"#,
            r#"cell{}(box{}(\dv{SortInt{}}("2")), b{}())"#,
        ),
    ];
    for (pattern, subject) in cell_pairs {
        let (result, readings, opened) =
            match_in(&unit_cell, pattern, subject, ReadingMode::Default);
        assert!(
            matches!(
                result,
                MatchResult::Undecided(UndecidedReason::ConstructorAttribute)
            ),
            "{pattern}: {result:?}"
        );
        assert_eq!(
            (readings, opened),
            (vec![CONSTRUCTORS_UNLESS_EQUATED], None)
        );
        let (result, readings, opened) =
            match_in(&unit_cell, pattern, subject, ReadingMode::Strict);
        assert!(
            matches!(
                result,
                MatchResult::Undecided(UndecidedReason::ConstructorAttribute)
            ),
            "{pattern}: {result:?}"
        );
        assert_eq!(
            (readings, opened),
            (
                vec![],
                Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
            )
        );
    }
}

/// [`set_definition`] with `#if` at the library `SortSet` and at `SortSSet`, a `SET.Set` sort of
/// `SortS` elements (no library Set: its element is not at `KItem`, `SetSortKind::Other`), and
/// these function equations, each named by its label:
/// - `pick(B, X) = #if B #then SetItem(X) #else .Set #fi`, and `pickFn` with `SetItem(fn(X))`
///   (`fn` partial, no equation);
/// - `pickTwo(B, X, Y)` with `SetItem(X) SetItem(Y)` at `SortSet`, and `pickTwoOther` and
///   `pickOneOther` with `sItem(X) sItem(Y)` and `sItem(X)` at `SortSSet`;
/// - `both() = SetItem(k1()) SetItem(k2())` and `same() = SetItem(k1()) SetItem(k3())`, where the
///   total constants `k1`, `k2`, `k3` have the one equations `k1() = 1`, `k2() = 2`, `k3() = 1`.
fn existence_definition() -> BackendDefinition {
    existence_definition_with("")
}

/// [`existence_definition`] with the sentences `extra` written too.
fn existence_definition_with(extra: &str) -> BackendDefinition {
    let equation = |label: &str, head: &str, sort: &str, arguments: &[(&str, &str)], rhs: &str| {
        let mut antecedent = r"\top{R}()".to_owned();
        for (index, (argument_sort, variable)) in arguments.iter().enumerate().rev() {
            antecedent = format!(
                r"\and{{R}}(\in{{{argument_sort}, R}}(X{index}:{argument_sort}, {variable}:{argument_sort}), {antecedent})"
            );
        }
        let parameters = arguments
            .iter()
            .enumerate()
            .map(|(index, (argument_sort, _))| format!("X{index}:{argument_sort}"))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            r#"axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), {antecedent}), \equals{{{sort}, R}}({head}{{}}({parameters}), \and{{{sort}}}({rhs}, \top{{{sort}}}()))) [label{{}}("{label}")]"#
        )
    };
    let item = |term: &str| format!("LblSetItem{{}}(inj{{SortS{{}}, SortKItem{{}}}}({term}))");
    let int_item =
        |term: &str| format!("LblSetItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({term}))");
    let concat = |left: &str, right: &str| format!("Lbl'Unds'Set'Unds'{{}}({left}, {right})");
    let if_set = |then: &str| format!("iteSet{{}}(B:SortBool{{}}, {then}, Lbl'Stop'Set{{}}())");
    let if_other = |then: &str| format!("iteSSet{{}}(B:SortBool{{}}, {then}, sUnit{{}}())");
    let picked = [("SortBool{}", "B"), ("SortS{}", "X")];
    let two = [("SortBool{}", "B"), ("SortS{}", "X"), ("SortS{}", "Y")];
    let constant = |head: &str, value: &str| {
        equation(
            head,
            head,
            "SortInt{}",
            &[],
            &format!(r#"\dv{{SortInt{{}}}}("{value}")"#),
        )
    };
    let sentences = [
        r#"hooked-symbol iteSet{}(SortBool{}, SortSet{}, SortSet{}) : SortSet{}
            [function{}(), total{}(), hook{}("KEQUAL.ite")]
        hooked-sort SortSSet{}
            [hook{}("SET.Set"), unit{}(sUnit{}()), element{}(sItem{}()), concat{}(sConcat{}())]
        hooked-symbol sUnit{}() : SortSSet{} [function{}(), total{}(), hook{}("SET.unit")]
        hooked-symbol sItem{}(SortS{}) : SortSSet{} [function{}(), total{}(), hook{}("SET.element")]
        hooked-symbol sConcat{}(SortSSet{}, SortSSet{}) : SortSSet{}
            [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
        hooked-symbol iteSSet{}(SortBool{}, SortSSet{}, SortSSet{}) : SortSSet{}
            [function{}(), total{}(), hook{}("KEQUAL.ite")]
        symbol pick{}(SortBool{}, SortS{}) : SortSet{} [function{}()]
        symbol pickFn{}(SortBool{}, SortS{}) : SortSet{} [function{}()]
        symbol pickTwo{}(SortBool{}, SortS{}, SortS{}) : SortSet{} [function{}()]
        symbol pickTwoOther{}(SortBool{}, SortS{}, SortS{}) : SortSSet{} [function{}()]
        symbol pickOneOther{}(SortBool{}, SortS{}) : SortSSet{} [function{}()]
        symbol k1{}() : SortInt{} [function{}(), total{}()]
        symbol k2{}() : SortInt{} [function{}(), total{}()]
        symbol k3{}() : SortInt{} [function{}(), total{}()]
        symbol both{}() : SortSet{} [function{}()]
        symbol same{}() : SortSet{} [function{}()]"#
            .to_owned(),
        equation(
            "pick",
            "pick",
            "SortSet{}",
            &picked,
            &if_set(&item("X:SortS{}")),
        ),
        equation(
            "pickFn",
            "pickFn",
            "SortSet{}",
            &picked,
            &if_set(&item("fn{}(X:SortS{})")),
        ),
        equation(
            "pickTwo",
            "pickTwo",
            "SortSet{}",
            &two,
            &if_set(&concat(&item("X:SortS{}"), &item("Y:SortS{}"))),
        ),
        equation(
            "pickTwoOther",
            "pickTwoOther",
            "SortSSet{}",
            &two,
            &if_other("sConcat{}(sItem{}(X:SortS{}), sItem{}(Y:SortS{}))"),
        ),
        equation(
            "pickOneOther",
            "pickOneOther",
            "SortSSet{}",
            &picked,
            &if_other("sItem{}(X:SortS{})"),
        ),
        constant("k1", "1"),
        constant("k2", "2"),
        constant("k3", "1"),
        equation(
            "both",
            "both",
            "SortSet{}",
            &[],
            &concat(&int_item("k1{}()"), &int_item("k2{}()")),
        ),
        equation(
            "same",
            "same",
            "SortSet{}",
            &[],
            &concat(&int_item("k1{}()"), &int_item("k3{}()")),
        ),
        extra.to_owned(),
    ]
    .join("\n");
    set_definition_with(&sentences)
}

/// Why the existence check does not show the equation labelled `label` gives a value.
fn value_not_shown(
    definition: &BackendDefinition,
    label: &str,
) -> Option<k_rust_backend::definedness::ValueNotShown> {
    let rule = definition
        .function_theory()
        .values()
        .flat_map(|groups| groups.values().flatten())
        .find(|rule| rule.attributes.label.as_deref() == Some(label))
        .unwrap_or_else(|| panic!("the definition has the equation {label}"));
    definition.equation_value_not_shown(rule)
}

/// The obligations left owed, each with the name of the application that owes it.
fn owed(definition: &BackendDefinition, label: &str) -> Vec<(Predicate, Option<String>)> {
    match value_not_shown(definition, label) {
        Some(k_rust_backend::definedness::ValueNotShown::Owed(owed)) => owed
            .into_iter()
            .map(|owed| (owed.obligation, owed.owed_by.map(|(name, _)| name)))
            .collect(),
        other => panic!("{label}: only obligations are left, not {other:?}"),
    }
}

/// The existence check is a reading of the text, which executes nothing: the deferred atom of
/// the operand `#if` does not evaluate means `\ceil` of it, and is decided as `\ceil` is. A set of
/// one element and no rest owes only its element's definedness (one element has no other to share
/// a value with), so `pick`, whose element is a variable, gives every instance a value, with no
/// reading. Its contrast `pickFn` differs only in the element, the partial `fn(X)`: the one
/// obligation left is `\ceil(fn(X))`, owed by `fn`, not the set's.
#[test]
fn the_existence_check_decides_a_deferred_singleton_set_by_its_element() {
    let definition = existence_definition();
    assert_eq!(value_not_shown(&definition, "pick"), None);
    let left = owed(&definition, "pickFn");
    assert_eq!(left.len(), 1, "{left:?}");
    assert!(
        matches!(&left[0], (Predicate::Ceil(_), Some(name)) if name == "fn"),
        "{left:?}"
    );
}

/// Two variable elements may denote one element. At the library Set the walk owes their
/// disequality (kk:t35-set-concat-overlap); at `SortSSet`, another `SET.Set` sort, what such a set
/// denotes is hook-at-declared-sort's open point: the walk, which takes no reading, meets it, so
/// the equation is not shown, and the cause names the point (the reading a default-mode walk
/// takes, `hook-carries`). A single element at that sort reaches no repeat, but whether its
/// element symbol `sItem` has a value at all is the same point: where the hook does not carry to
/// `SortSSet` it is a declared symbol. So `pickOneOther` is not shown either, for the same cause,
/// while the library's singleton `pick` is shown (the contrast differs only in the sort).
#[test]
fn a_deferred_set_of_two_elements_keeps_its_condition_and_its_sort_open_point() {
    use k_rust_backend::definedness::ValueNotShown;
    let definition = existence_definition();
    let library = owed(&definition, "pickTwo");
    assert!(
        matches!(library.as_slice(), [(Predicate::Not(_), None)]),
        "{library:?}"
    );
    for label in ["pickTwoOther", "pickOneOther"] {
        let other = value_not_shown(&definition, label);
        assert!(
            matches!(&other, Some(ValueNotShown::AnsweredOpenPoint(readings))
            if readings.iter().map(|reading| (reading.parameter, reading.reading)).eq(
                [("hook-at-declared-sort", "hook-carries")]
            )),
            "{label}: {other:?}"
        );
    }
    assert_eq!(value_not_shown(&definition, "pick"), None);
}

/// Where the text writes the F1 sentence `∃V. V = sItem(K)` for `SortSSet`'s element symbol
/// (introduction-to-matching-logic.tex:960-964, kk:t397 reason (2); the sentence a kompiled
/// text writes for a `functional` or `total` declaration), `sItem` has a value at every element
/// whether or not the hook carries, so `pickOneOther`'s one element owes only its own
/// definedness and the equation is shown, with no reading. The contrast without the sentence
/// ([`a_deferred_set_of_two_elements_keeps_its_condition_and_its_sort_open_point`]) is
/// AnsweredOpenPoint. Two elements still reach the repeat, the same point, with the sentence.
#[test]
fn a_singleton_at_another_set_sort_is_shown_on_its_element_symbols_written_value() {
    use k_rust_backend::definedness::ValueNotShown;
    let definition = existence_definition_with(
        r"axiom{R} \exists{R}(Val:SortSSet{}, \equals{SortSSet{}, R}(Val:SortSSet{}, sItem{}(K:SortS{}))) []",
    );
    assert_eq!(value_not_shown(&definition, "pickOneOther"), None);
    let two = value_not_shown(&definition, "pickTwoOther");
    assert!(
        matches!(&two, Some(ValueNotShown::AnsweredOpenPoint(readings))
        if readings.iter().map(|reading| (reading.parameter, reading.reading)).eq(
            [("hook-at-declared-sort", "hook-carries")]
        )),
        "{two:?}"
    );
}

/// Two set elements that are applications of equation heads are not apart by their shape, so the
/// walk owes their disequality. The text's own equations give `k1()` the value 1 and `k2()` the
/// value 2 in every model, so the disequality holds and `both` gives a value. Its contrast `same`
/// differs only in `k3()`, whose value is 1 too: the disequality stays owed.
#[test]
fn set_elements_whose_values_are_different_literals_owe_no_disequality() {
    let definition = existence_definition();
    assert_eq!(value_not_shown(&definition, "both"), None);
    let left = owed(&definition, "same");
    assert!(
        matches!(left.as_slice(), [(Predicate::Not(_), None)]),
        "{left:?}"
    );
}

/// [`set_definition`] with the cell collection of a `multiplicity="*" type="Set"` cell `<x>`
/// (holding an `Int`) under the cell `<xs>`, declared as kcompile writes it: the element symbol
/// `XCellSetItem` is `function` with the `SET.element` hook, and no sentence states its value
/// (no F1). `<x>` carries its written F1, as a `functional` constructor's does, and is a
/// subsort of `KItem`, so that the library's `SetItem` can hold it too. Beside it, `SortYSet`,
/// hooked `SET.Set` with the same element shape (`ySetItem`, `function` with the `SET.element`
/// hook at `SortXCell`, no F1) but no collection cell: it passes neither
/// kk:t405-hook-attribute [ruling.kore] (2)'s test nor (5)'s.
fn cell_set_definition() -> BackendDefinition {
    set_definition_with(
        r#"sort SortXCell{} []
        sort SortXsCell{} []
        hooked-sort SortXCellSet{}
            [concat{}(Lbl'Unds'XCellSet'Unds'{}()), element{}(LblXCellSetItem{}()),
             hook{}("SET.Set"), unit{}(Lbl'Stop'XCellSet{}())]
        symbol Lbl'-LT-'x'-GT-'{}(SortInt{}) : SortXCell{}
            [cell{}(), constructor{}(), functional{}(), injective{}()]
        hooked-symbol LblXCellSetItem{}(SortXCell{}) : SortXCellSet{}
            [function{}(), hook{}("SET.element")]
        hooked-symbol Lbl'Stop'XCellSet{}() : SortXCellSet{} [function{}(), hook{}("SET.unit")]
        hooked-symbol Lbl'Unds'XCellSet'Unds'{}(SortXCellSet{}, SortXCellSet{}) : SortXCellSet{}
            [element{}(LblXCellSetItem{}()), function{}(), hook{}("SET.concat"), idem{}(),
             unit{}(Lbl'Stop'XCellSet{}())]
        symbol Lbl'-LT-'xs'-GT-'{}(SortXCellSet{}) : SortXsCell{}
            [cell{}(), constructor{}(), functional{}(), injective{}()]
        axiom{R} \exists{R}(Val:SortXCell{}, \equals{SortXCell{}, R}(Val:SortXCell{}, Lbl'-LT-'x'-GT-'{}(K0:SortInt{}))) [functional{}()]
        axiom{R} \exists{R}(Value:SortKItem{}, \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortXCell{}, SortKItem{}}(From:SortXCell{}))) [subsort{SortXCell{}, SortKItem{}}()]
        hooked-sort SortYSet{}
            [concat{}(ySetConcat{}()), element{}(ySetItem{}()), hook{}("SET.Set"),
             unit{}(ySetUnit{}())]
        hooked-symbol ySetItem{}(SortXCell{}) : SortYSet{} [function{}(), hook{}("SET.element")]
        hooked-symbol ySetUnit{}() : SortYSet{} [function{}(), hook{}("SET.unit")]
        hooked-symbol ySetConcat{}(SortYSet{}, SortYSet{}) : SortYSet{}
            [element{}(ySetItem{}()), function{}(), hook{}("SET.concat"), unit{}(ySetUnit{}())]"#,
    )
}

/// The predicate simplifier's decision of `\ceil(subject)` in a scope of `mode`, with the
/// readings it recorded and the point it stopped at, as [`decide_in`] gives them for the
/// deferred atom.
fn ceil_in(
    definition: &BackendDefinition,
    subject: &str,
    mode: ReadingMode,
) -> (
    Option<Predicate>,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
) {
    let ceil = Predicate::Ceil(internal_term(definition, subject));
    let scope = ReadingScope::enter(mode);
    let decided = simplify_predicate_with_solver(
        definition,
        &ceil,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .ok();
    let readings = scope
        .readings()
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect();
    (decided, readings, scope.opened())
}

/// A non-empty cell set at the collection sort of a `multiplicity="*" type="Set"` cell, as
/// kcompile writes it: the generated element symbol `XCellSetItem` is `function` and not
/// `total`, and no sentence of the text states its value (F1). The sort passes
/// kk:t405-hook-attribute [ruling.kore] (5)'s reader's test of a cell collection's sort, where
/// K's text states the `SET.element` hook at the collection's own sort: the element is the
/// collection of one instance, one element (t405 [ruling] A; [ruling.kore] (2) "passes by (5)",
/// and (5)'s convention). So the set of one defined element `<x>(1)` is defined in either mode,
/// on no reading and with no stop (a8 Q74). The library's `SetItem` of the same element decides
/// the same. The contrast `ySetItem`, the same declaration at a sort with no collection cell,
/// keeps DEFERDEF-6's answer (a8 Q50): Default True recording `hook-carries`, Strict one opaque
/// `\ceil`.
#[test]
fn a_cell_set_has_its_element_value_stated_by_its_hook() {
    use k_rust_backend::term::{CollectionMetadata, SetSortKind};
    let definition = cell_set_definition();
    let kind =
        definition
            .symbols()
            .values()
            .find_map(|symbol| match &symbol.attributes.collection {
                Some(CollectionMetadata::Set(set))
                    if set.list_sort.to_string() == "SortXCellSet" =>
                {
                    Some(set.set_kind)
                }
                _ => None,
            });
    assert_eq!(kind, Some(SetSortKind::CellCollection));
    let cell = r#"Lbl'-LT-'x'-GT-'{}(\dv{SortInt{}}("1"))"#;
    let cell_set = format!("LblXCellSetItem{{}}({cell})");
    let library = format!("LblSetItem{{}}(inj{{SortXCell{{}}, SortKItem{{}}}}({cell}))");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        for set in [&cell_set, &library] {
            assert_eq!(
                ceil_in(&definition, set, mode),
                (Some(Predicate::True), vec![], None),
                "{mode:?}: {set}"
            );
        }
    }
    // The contrast, differing only in the cause: `ySetItem` has `XCellSetItem`'s declaration
    // at a sort with no collection cell, so the sort passes neither test and its element's
    // value is the reading `hook-carries` (kk:t207-hook-result-sort (7)): a default-mode scope
    // takes and records it; a strict scope withholds it and leaves one opaque `\ceil`, with no
    // stop (no step depends on it here).
    let other = format!("ySetItem{{}}({cell})");
    assert_eq!(
        ceil_in(&definition, &other, ReadingMode::Default),
        (
            Some(Predicate::True),
            vec![("hook-at-declared-sort", "hook-carries")],
            None
        ),
        "default: {other}"
    );
    assert_eq!(
        ceil_in(&definition, &other, ReadingMode::Strict),
        (
            Some(Predicate::Ceil(internal_term(&definition, &other))),
            vec![],
            None
        ),
        "strict: {other}"
    );
}

/// Map and List collections at the library's sorts, at a cell collection's sort and at a sort of
/// the text's own, in the shapes kcompile writes (t39-cell-collection-map/kore.txt,
/// t813-list-cell-collection/kore.txt): a Map cell collection `<accts>` of `<acct>` instances
/// keyed on `<id>`, whose generated binding symbol is `function` and not `total` with no F1
/// sentence; a List cell collection `<ys>` of `<y>` instances, likewise; `SortZMap` with the
/// cell map's declarations at a sort with no collection cell and its binding's F1 sentence
/// written; `SortWList` likewise beside the List cell collection.
fn cell_map_and_list_definition() -> BackendDefinition {
    let cell = |name: &str, arguments: &str, sort: &str, variables: &str| {
        format!(
            r"symbol Lbl'-LT-'{name}'-GT-'{{}}({arguments}) : {sort}{{}}
                [cell{{}}(), constructor{{}}(), functional{{}}(), injective{{}}()]
            axiom{{R}} \exists{{R}}(Val:{sort}{{}}, \equals{{{sort}{{}}, R}}(Val:{sort}{{}}, Lbl'-LT-'{name}'-GT-'{{}}({variables}))) [functional{{}}()]"
        )
    };
    let collection = |sort: &str, hook: &str, unit: &str, element: &str, concat: &str| {
        format!(
            r#"hooked-sort {sort}{{}} [concat{{}}({concat}{{}}()), element{{}}({element}{{}}()),
                hook{{}}("{hook}.{kind}"), unit{{}}({unit}{{}}())]
            hooked-symbol {unit}{{}}() : {sort}{{}} [function{{}}(), hook{{}}("{hook}.unit")]
            hooked-symbol {concat}{{}}({sort}{{}}, {sort}{{}}) : {sort}{{}}
                [element{{}}({element}{{}}()), function{{}}(), hook{{}}("{hook}.concat"),
                 unit{{}}({unit}{{}}())]"#,
            kind = if hook == "MAP" { "Map" } else { "List" },
        )
    };
    let one_value = |symbol: &str, sort: &str, arguments: &str| {
        format!(
            r"axiom{{R}} \exists{{R}}(Val:{sort}{{}}, \equals{{{sort}{{}}, R}}(Val:{sort}{{}}, {symbol}{{}}({arguments}))) [functional{{}}()]"
        )
    };
    let sentences = [
        "sort SortIdCell{} [] sort SortBalCell{} [] sort SortAcctCell{} [] sort SortAcctsCell{} []"
            .to_owned(),
        "sort SortYCell{} [] sort SortYsCell{} []".to_owned(),
        cell("id", "SortInt{}", "SortIdCell", "K0:SortInt{}"),
        cell("bal", "SortInt{}", "SortBalCell", "K0:SortInt{}"),
        cell(
            "acct",
            "SortIdCell{}, SortBalCell{}",
            "SortAcctCell",
            "K0:SortIdCell{}, K1:SortBalCell{}",
        ),
        cell(
            "accts",
            "SortAcctCellMap{}",
            "SortAcctsCell",
            "K0:SortAcctCellMap{}",
        ),
        cell("y", "SortInt{}", "SortYCell", "K0:SortInt{}"),
        cell("ys", "SortYCellList{}", "SortYsCell", "K0:SortYCellList{}"),
        collection(
            "SortAcctCellMap",
            "MAP",
            "Lbl'Stop'AcctCellMap",
            "LblAcctCellMapItem",
            "Lbl'Unds'AcctCellMap'Unds'",
        ),
        r#"hooked-symbol LblAcctCellMapItem{}(SortIdCell{}, SortAcctCell{}) : SortAcctCellMap{}
            [function{}(), hook{}("MAP.element")]"#
            .to_owned(),
        collection("SortZMap", "MAP", "zMapUnit", "zMapItem", "zMapConcat"),
        r#"hooked-symbol zMapItem{}(SortIdCell{}, SortAcctCell{}) : SortZMap{}
            [function{}(), hook{}("MAP.element")]"#
            .to_owned(),
        one_value("zMapItem", "SortZMap", "K0:SortIdCell{}, V0:SortAcctCell{}"),
        collection(
            "SortYCellList",
            "LIST",
            "Lbl'Stop'YCellList",
            "LblYCellListItem",
            "Lbl'Unds'YCellList'Unds'",
        ),
        r#"hooked-symbol LblYCellListItem{}(SortYCell{}) : SortYCellList{}
            [function{}(), hook{}("LIST.element")]"#
            .to_owned(),
        collection("SortWList", "LIST", "wListUnit", "wListItem", "wListConcat"),
        r#"hooked-symbol wListItem{}(SortYCell{}) : SortWList{}
            [function{}(), hook{}("LIST.element")]"#
            .to_owned(),
        one_value("wListItem", "SortWList", "K0:SortYCell{}"),
        collection(
            "SortMap",
            "MAP",
            "Lbl'Stop'Map",
            "LblMapItem",
            "Lbl'Unds'Map'Unds'",
        ),
        r#"hooked-symbol LblMapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
            [function{}(), total{}(), hook{}("MAP.element")]"#
            .to_owned(),
        collection(
            "SortList",
            "LIST",
            "Lbl'Stop'List",
            "LblListItem",
            "Lbl'Unds'List'Unds'",
        ),
        r#"hooked-symbol LblListItem{}(SortKItem{}) : SortList{}
            [function{}(), total{}(), hook{}("LIST.element")]"#
            .to_owned(),
    ];
    set_definition_with(&sentences.join("\n"))
}

/// What K's text states of a Map or List collection's value, by its sort (a8 Q74, answers of
/// 2026-12-04):
/// - the library's Map and List: `MAP.element`, `LIST.element` and `LIST.concat` have a value
///   at every argument, `MAP.concat` exactly at two maps with no key in common
///   (kk:t36-map-concat): no reading in either mode;
/// - a Map cell collection's sort, by kk:t405-hook-attribute [ruling.kore] (5)'s reader's test:
///   the binding of the key cell's content to the instance is one element, the concatenation of
///   two collections with no key in common their union, and a shared key no value (t405
///   [ruling] A): no reading in either mode;
/// - a List cell collection's sort (kk:t207-hook-result-sort (6)) and a Map or List sort of
///   the text's own (t207 (7)): K's text states neither the element (where no F1 sentence is
///   written) nor the concatenation, of distinct elements as of a repeated one. The value
///   rests on the reading `hook-carries` of hook-at-declared-sort: a default-mode scope takes
///   and records it, a strict one withholds it and leaves one opaque `\ceil` (no step depends on
///   it here, so no stop).
#[test]
fn map_and_list_values_are_stated_at_library_and_cell_map_sorts_and_read_elsewhere() {
    use k_rust_backend::term::{CollectionMetadata, CollectionSortKind};
    let definition = cell_map_and_list_definition();
    let kind_of = |sort: &str| {
        definition
            .symbols()
            .values()
            .find_map(|symbol| match &symbol.attributes.collection {
                Some(CollectionMetadata::Map(map)) if map.map_sort.to_string() == sort => {
                    Some(map.map_kind)
                }
                Some(CollectionMetadata::List(list)) if list.list_sort.to_string() == sort => {
                    Some(list.set_kind)
                }
                _ => None,
            })
    };
    assert_eq!(kind_of("SortMap"), Some(CollectionSortKind::Library));
    assert_eq!(kind_of("SortList"), Some(CollectionSortKind::Library));
    assert_eq!(
        kind_of("SortAcctCellMap"),
        Some(CollectionSortKind::CellCollection)
    );
    assert_eq!(
        kind_of("SortZMap"),
        Some(CollectionSortKind::Other {
            element_value_written: true
        })
    );
    assert_eq!(
        kind_of("SortYCellList"),
        Some(CollectionSortKind::Other {
            element_value_written: false
        })
    );
    assert_eq!(
        kind_of("SortWList"),
        Some(CollectionSortKind::Other {
            element_value_written: true
        })
    );
    let int = |n: u32| format!(r#"\dv{{SortInt{{}}}}("{n}")"#);
    let id = |n: u32| format!("Lbl'-LT-'id'-GT-'{{}}({})", int(n));
    let acct = |n: u32| {
        format!(
            "Lbl'-LT-'acct'-GT-'{{}}({}, Lbl'-LT-'bal'-GT-'{{}}({}))",
            id(n),
            int(0)
        )
    };
    let binding = |symbol: &str, n: u32| format!("{symbol}{{}}({}, {})", id(n), acct(n));
    let concat = |symbol: &str, left: &str, right: &str| format!("{symbol}{{}}({left}, {right})");
    let kitem = |n: u32| format!("inj{{SortInt{{}}, SortKItem{{}}}}({})", int(n));
    let library_binding = |n: u32| format!("LblMapItem{{}}({}, {})", kitem(n), kitem(n + 10));
    let y = |n: u32| format!("Lbl'-LT-'y'-GT-'{{}}({})", int(n));
    let item = |symbol: &str, n: u32| format!("{symbol}{{}}({})", y(n));
    let cell_concat = "Lbl'Unds'AcctCellMap'Unds'";
    let library_list_item = |n: u32| format!("LblListItem{{}}({})", kitem(n));
    let stated = [
        library_binding(1),
        concat(
            "Lbl'Unds'Map'Unds'",
            &library_binding(1),
            &library_binding(2),
        ),
        library_list_item(1),
        concat(
            "Lbl'Unds'List'Unds'",
            &library_list_item(1),
            &library_list_item(1),
        ),
        binding("LblAcctCellMapItem", 1),
        concat(
            cell_concat,
            &binding("LblAcctCellMapItem", 1),
            &binding("LblAcctCellMapItem", 2),
        ),
        // The F1 sentence of `zMapItem` is written, and one binding is no concatenation.
        binding("zMapItem", 1),
        item("wListItem", 1),
    ];
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        for subject in &stated {
            assert_eq!(
                ceil_in(&definition, subject, mode),
                (Some(Predicate::True), vec![], None),
                "{mode:?}: {subject}"
            );
        }
        // A shared key at the library's Map: no value (kk:t36-map-concat), with no reading.
        let shared = concat(
            "Lbl'Unds'Map'Unds'",
            &library_binding(1),
            &library_binding(1),
        );
        assert_eq!(
            ceil_in(&definition, &shared, mode),
            (Some(Predicate::False), vec![], None),
            "{mode:?}: {shared}"
        );
    }
    // A shared key at the cell Map collection: two Map collections with a key in common have no
    // concatenation (kk:t405-hook-attribute [ruling] A), so hook-at-declared-sort is not read.
    // That the two bindings share a key is what rests on readings: the key is the content of
    // the `<id>` cell, `Lbl'-LT-'id'-GT-'(1)`, which denotes one element only by its
    // constructor's one value (kk:t400-ctor-functional, constructor-term-value-count) or by the
    // meaning of its `functional` attribute with its written functional axiom
    // (kk:t397-functional-attribute-alone, functional-attribute-meaning). A default-mode scope
    // takes and records both; a strict one stops on both, as at any equality of two cell
    // instances' keys.
    let shared = concat(
        cell_concat,
        &binding("LblAcctCellMapItem", 1),
        &binding("LblAcctCellMapItem", 1),
    );
    assert_eq!(
        ceil_in(&definition, &shared, ReadingMode::Default),
        (
            Some(Predicate::False),
            vec![
                ("constructor-term-value-count", "one-value"),
                ("functional-attribute-meaning", "functional-axiom"),
            ],
            None
        ),
        "default: {shared}"
    );
    assert_eq!(
        ceil_in(&definition, &shared, ReadingMode::Strict),
        (
            None,
            vec![],
            OpenPoints::of([
                OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
                OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
            ])
        ),
        "strict: {shared}"
    );
    // The contrasts, each differing from a stated case only in its sort.
    let read = [
        // The List cell collection's element: no F1 sentence, and t405 (5) states no LIST hook.
        item("LblYCellListItem", 1),
        concat(
            "Lbl'Unds'YCellList'Unds'",
            &item("LblYCellListItem", 1),
            &item("LblYCellListItem", 2),
        ),
        // Distinct keys at a Map sort of the text's own: the concatenation is not stated.
        concat(
            "zMapConcat",
            &binding("zMapItem", 1),
            &binding("zMapItem", 2),
        ),
        // Two items of a List sort of the text's own, its element's F1 sentence written.
        concat("wListConcat", &item("wListItem", 1), &item("wListItem", 2)),
    ];
    for subject in &read {
        assert_eq!(
            ceil_in(&definition, subject, ReadingMode::Default),
            (
                Some(Predicate::True),
                vec![("hook-at-declared-sort", "hook-carries")],
                None
            ),
            "default: {subject}"
        );
        assert_eq!(
            ceil_in(&definition, subject, ReadingMode::Strict),
            (
                Some(Predicate::Ceil(internal_term(&definition, subject))),
                vec![],
                None
            ),
            "strict: {subject}"
        );
    }
    // A shared key at the Map sort of the text's own: no value under `hook-carries`, which a
    // default-mode scope takes and records, with the two readings on which the keys' equality
    // rests, as at the cell Map above; a strict scope stops at the keys' equality, on the two
    // points it rests on, as at the cell Map (re-recorded: an opaque `\ceil` was expected
    // before the keys were asked).
    let shared = concat(
        "zMapConcat",
        &binding("zMapItem", 1),
        &binding("zMapItem", 1),
    );
    assert_eq!(
        ceil_in(&definition, &shared, ReadingMode::Default),
        (
            Some(Predicate::False),
            vec![
                ("constructor-term-value-count", "one-value"),
                ("functional-attribute-meaning", "functional-axiom"),
                ("hook-at-declared-sort", "hook-carries"),
            ],
            None
        ),
        "default: {shared}"
    );
    assert_eq!(
        ceil_in(&definition, &shared, ReadingMode::Strict),
        (
            None,
            vec![],
            OpenPoints::of([
                OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
                OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
            ])
        ),
        "strict: {shared}"
    );
}

/// A record, not an acceptance test: for each text in `KRUST_SET_SORT_KINDS` (separated by `:`),
/// loads it and prints every `SET.Set` sort with its kind (the library's, a cell collection's or
/// another), its element symbol and, at another sort, whether the text writes that symbol's
/// one-value sentence (F1).
/// Where it is not written, a set holding an element at that sort is defined only under the
/// reading hook-carries (`SetSortKind::element_open_point`). The summary line counts the cell
/// collection sorts and the sorts where that reading is asked.
///
/// A text is a kompiled directory, loaded at the main module its `runtime.json` names, or a
/// `.kore` file, loaded at its last module (where a kompiled text writes its main one). With
/// `KRUST_SET_SORT_KINDS_FILE` set, the texts are that file's lines instead. A text that does not
/// read, parse or load is printed as `skipped` with its cause and the record goes on; each loaded
/// text prints one line `summary TEXT CELL-SET-SORTS CELL-SET-SORTS-WITHOUT-F1`.
#[test]
#[ignore = "a record over kompiled texts named by KRUST_SET_SORT_KINDS"]
fn kompiled_set_sorts_and_their_element_symbols_written_value() {
    use k_rust_backend::term::{CollectionMetadata, SetSortKind};
    let texts = match std::env::var("KRUST_SET_SORT_KINDS_FILE") {
        Ok(file) => std::fs::read_to_string(file).expect("KRUST_SET_SORT_KINDS_FILE reads"),
        Err(_) => std::env::var("KRUST_SET_SORT_KINDS")
            .expect("KRUST_SET_SORT_KINDS names kompiled texts separated by `:`")
            .replace(':', "\n"),
    };
    let load = |text: &std::path::Path| -> Result<BackendDefinition, String> {
        let (file, main_module) = if text.is_dir() {
            let runtime: serde_json::Value = serde_json::from_str(
                &std::fs::read_to_string(text.join("runtime.json"))
                    .map_err(|error| format!("runtime.json: {error}"))?,
            )
            .map_err(|error| format!("runtime.json: {error}"))?;
            let main_module = runtime["main_module"]
                .as_str()
                .ok_or("runtime.json names no main module")?
                .to_owned();
            (text.join("definition.kore"), Some(main_module))
        } else {
            (text.to_path_buf(), None)
        };
        let source = std::fs::read_to_string(&file).map_err(|error| format!("read: {error}"))?;
        let syntax = parse_definition(&source).map_err(|error| format!("parse: {error}"))?;
        let main_module = match main_module {
            Some(name) => name,
            None => syntax
                .modules
                .last()
                .map(|module| module.name.clone())
                .ok_or("no module")?,
        };
        BackendDefinition::internalize(&syntax, &main_module)
            .map_err(|error| format!("load {main_module}: {error}"))
    };
    let mut unpaired = Vec::new();
    for text in texts.lines().map(str::trim).filter(|path| !path.is_empty()) {
        let directory = std::path::Path::new(text);
        let definition = match load(directory) {
            Ok(definition) => definition,
            Err(cause) => {
                println!("skipped {text}: {}", cause.lines().next().unwrap_or(""));
                continue;
            }
        };
        let main_module = definition.main_module().to_string();
        let mut sorts = std::collections::BTreeMap::new();
        for symbol in definition.symbols().values() {
            if let Some(CollectionMetadata::Set(set)) = &symbol.attributes.collection {
                sorts.insert(set.list_sort.to_string(), set.clone());
            }
        }
        let hooked = definition
            .sorts()
            .iter()
            .filter(|(_, info)| info.hook.as_deref() == Some("SET.Set"))
            .map(|(name, _)| name.to_string())
            .collect::<Vec<_>>();
        if hooked != sorts.keys().cloned().collect::<Vec<_>>() {
            unpaired.push(text.to_owned());
        }
        println!("{} ({main_module}):", directory.display());
        let cell_sets = sorts
            .values()
            .filter(|set| set.set_kind == SetSortKind::CellCollection)
            .count();
        let unwritten = sorts
            .values()
            .filter(|set| set.set_kind.element_open_point().is_some())
            .count();
        println!("summary {text} {cell_sets} {unwritten}");
        for (sort, set) in &sorts {
            let written = match set.set_kind {
                SetSortKind::Library => "unread at the library's sort".to_owned(),
                SetSortKind::CellCollection => "unread at a cell collection's sort".to_owned(),
                SetSortKind::Other {
                    element_value_written,
                } => element_value_written.to_string(),
            };
            println!(
                "  {sort}: {:?}, element {}, element_value_written {written}, element_open_point {:?}",
                set.set_kind,
                set.symbols.element,
                set.set_kind.element_open_point(),
            );
        }
    }
    assert!(
        unpaired.is_empty(),
        "every sort hooked SET.Set is some symbol's set collection: {unpaired:?}"
    );
}

/// Over `Nat` (`z`, `s`), the function `pred` with the one equation `pred(s(X)) = X` and no
/// `total` claim, the conditional `iteNat` (`KEQUAL.ite`), and the rule
/// `go(X) => done(#if true #then z #else pred(pred(X)) #fi)`, whose discarded operand the steps
/// of `crate::deferred` do not decide: the outer `pred`'s equation matches only once the inner
/// application has its value.
fn ground_value_definition() -> BackendDefinition {
    let source = r#"[] module MAIN
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            sort SortNat{} []
            sort SortState{} []
            symbol z{}() : SortNat{} [constructor{}(), functional{}()]
            symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
            symbol pred{}(SortNat{}) : SortNat{} [function{}()]
            hooked-symbol iteNat{}(SortBool{}, SortNat{}, SortNat{}) : SortNat{}
                [function{}(), total{}(), hook{}("KEQUAL.ite")]
            symbol go{}(SortNat{}) : SortState{} [constructor{}()]
            symbol done{}(SortNat{}) : SortState{} [constructor{}()]
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(VarX:SortNat{})), \top{R}())), \equals{SortNat{}, R}(pred{}(X0:SortNat{}), \and{SortNat{}}(VarX:SortNat{}, \top{SortNat{}}()))) [label{}("pred")]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(go{}(X:SortNat{}), \top{SortState{}}()),
                done{}(iteNat{}(\dv{SortBool{}}("true"), z{}(), pred{}(pred{}(X:SortNat{}))))
            ) [label{}("go")]
        endmodule []"#;
    let syntax = with_constructor_axioms(parse_definition(source).expect("the definition parses"));
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
}

/// The leaves of running `start` without a solver: a step whose definedness the run does not
/// decide keeps both the step's end and the state where the step is undefined.
fn run_go(definition: &BackendDefinition, start: &str) -> Vec<(Term, Vec<Predicate>, HaltReason)> {
    execute(
        definition,
        Pattern {
            term: internal_term(definition, start),
            constraints: Vec::new(),
        },
        ExecutionOptions::default(),
    )
    .leaves
    .into_iter()
    .map(|leaf| {
        (
            leaf.pattern.term,
            leaf.pattern.constraints,
            leaf.halt_reason,
        )
    })
    .collect()
}

#[test]
fn a_ground_discarded_operand_that_evaluates_to_a_value_is_defined() {
    // `pred(pred(s(s(z))))` is `z` by two instances of `pred`'s equation, which declares no
    // `total`: `\ceil` of it holds with `z` as the witness. So the state where the discarded
    // operand is undefined is no end of the run, which has one end, `done(z)`, owing nothing.
    let definition = ground_value_definition();
    let operand = "pred{}(pred{}(s{}(s{}(z{}()))))";
    let (decided, _) = decide(&definition, operand);
    assert_eq!(decided, Predicate::True);
    let leaves = run_go(&definition, "go{}(s{}(s{}(z{}())))");
    let [(term, constraints, halt)] = leaves.as_slice() else {
        panic!("{leaves:#?}");
    };
    assert!(matches!(halt, HaltReason::Stuck), "{halt:?}");
    assert_eq!(*term, internal_term(&definition, "done{}(z{}())"));
    assert_eq!(*constraints, []);
}

#[test]
fn a_ground_discarded_operand_with_no_equation_at_its_argument_stays_open() {
    // `pred(pred(s(z)))` is `pred(z)`, at which no equation of `pred` applies and no claim
    // states a value: its definedness is not decided, so the atom stays open, and the run keeps
    // the end where the operand is defined beside the state where it is not.
    let definition = ground_value_definition();
    let operand = "pred{}(pred{}(s{}(z{}())))";
    let (decided, _) = decide(&definition, operand);
    assert_eq!(decided, defined(&definition, operand));
    let leaves = run_go(&definition, "go{}(s{}(z{}()))");
    let [(undefined, unless, _), (done, owing, halt)] = leaves.as_slice() else {
        panic!("{leaves:#?}");
    };
    assert_eq!(*undefined, internal_term(&definition, "go{}(s{}(z{}()))"));
    assert_eq!(
        *unless,
        [Predicate::Not(Arc::new(defined(&definition, operand)))]
    );
    assert!(matches!(halt, HaltReason::Stuck), "{halt:?}");
    assert_eq!(*done, internal_term(&definition, "done{}(z{}())"));
    assert_eq!(*owing, [defined(&definition, operand)]);
}

/// Over `Nat` (`z`, `s`) and its lists (`nil`, `cons`), none of whose functions claims `total`:
/// `all`, a recursion over a finite list whose step is a short circuit discarding the recursive
/// call (`all(cons(X, R)) = false andThenBool all(R)`, `all(nil) = true`); `upto`, which builds a
/// list of `z`s as long as its argument; and `bad`, which builds the same list but ends it at
/// `tl(nil)`, at which no equation of `tl` applies. An atom `Defined(all(upto(N)))` is left open
/// by the steps of `crate::deferred` (no equation of `all` matches `upto(N)` before it has its
/// value), and the evaluation of its ground subject conjoins the deferred atom of the call it
/// discarded, `Defined(all(R))` at the list's tail, which is decided by evaluating in turn.
fn recursive_discard_definition() -> BackendDefinition {
    let source = r#"[] module MAIN
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            sort SortNat{} []
            sort SortNats{} []
            symbol z{}() : SortNat{} [constructor{}(), functional{}()]
            symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
            symbol nil{}() : SortNats{} [constructor{}(), functional{}()]
            symbol cons{}(SortNat{}, SortNats{}) : SortNats{} [constructor{}(), functional{}(), injective{}()]
            symbol upto{}(SortNat{}) : SortNats{} [function{}()]
            symbol bad{}(SortNat{}) : SortNats{} [function{}()]
            symbol tl{}(SortNats{}) : SortNats{} [function{}()]
            symbol all{}(SortNats{}) : SortBool{} [function{}()]
            hooked-symbol andThenBool{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.andThen")]
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, z{}()), \top{R}())), \equals{SortNats{}, R}(upto{}(X0:SortNat{}), \and{SortNats{}}(nil{}(), \top{SortNats{}}()))) [label{}("upto-z")]
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(VarN:SortNat{})), \top{R}())), \equals{SortNats{}, R}(upto{}(X0:SortNat{}), \and{SortNats{}}(cons{}(z{}(), upto{}(VarN:SortNat{})), \top{SortNats{}}()))) [label{}("upto-s")]
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, z{}()), \top{R}())), \equals{SortNats{}, R}(bad{}(X0:SortNat{}), \and{SortNats{}}(tl{}(nil{}()), \top{SortNats{}}()))) [label{}("bad-z")]
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(VarN:SortNat{})), \top{R}())), \equals{SortNats{}, R}(bad{}(X0:SortNat{}), \and{SortNats{}}(cons{}(z{}(), bad{}(VarN:SortNat{})), \top{SortNats{}}()))) [label{}("bad-s")]
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNats{}, R}(X0:SortNats{}, cons{}(VarX:SortNat{}, VarL:SortNats{})), \top{R}())), \equals{SortNats{}, R}(tl{}(X0:SortNats{}), \and{SortNats{}}(VarL:SortNats{}, \top{SortNats{}}()))) [label{}("tl")]
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNats{}, R}(X0:SortNats{}, nil{}()), \top{R}())), \equals{SortBool{}, R}(all{}(X0:SortNats{}), \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}()))) [label{}("all-nil")]
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNats{}, R}(X0:SortNats{}, cons{}(VarX:SortNat{}, VarL:SortNats{})), \top{R}())), \equals{SortBool{}, R}(all{}(X0:SortNats{}), \and{SortBool{}}(andThenBool{}(\dv{SortBool{}}("false"), all{}(VarL:SortNats{})), \top{SortBool{}}()))) [label{}("all-cons")]
        endmodule []"#;
    let syntax = with_constructor_axioms(parse_definition(source).expect("the definition parses"));
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
}

/// `s(s(..(z)..))`, `n` applications of `s`.
fn numeral(n: usize) -> String {
    format!("{}z{{}}(){}", "s{}(".repeat(n), ")".repeat(n))
}

#[test]
fn a_ground_discarded_recursion_over_a_finite_list_is_defined() {
    // `all(upto(3))` is `false` where `all(cons(z, cons(z, nil)))` is defined, which is `false`
    // where `all(cons(z, nil))` is, which is `false` where `all(nil)` is, which is `true`: each
    // conjoined atom is a ground subject that evaluates to a value, so `\ceil` holds.
    //
    // A list of 20 is decided too: each conjoined atom is evaluated after the evaluation that
    // conjoined it returned, so the chain is counted in evaluations, not nested past the 8
    // evaluations that may open one inside another.
    let definition = recursive_discard_definition();
    for length in [3, 20] {
        let operand = format!("all{{}}(upto{{}}({}))", numeral(length));
        let (decided, _) = decide(&definition, &operand);
        assert_eq!(decided, Predicate::True, "{length}");
    }
}

#[test]
fn a_ground_discarded_recursion_that_reaches_no_value_stays_open() {
    // `all(bad(2))` is `false` where `all(cons(z, tl(nil)))` is defined, which is `false` where
    // `all(tl(nil))` is, which no equation evaluates: the last conjoined atom is not decided, so
    // neither is the first.
    let definition = recursive_discard_definition();
    let operand = format!("all{{}}(bad{{}}({}))", numeral(2));
    let (decided, _) = decide(&definition, &operand);
    assert_eq!(decided, defined(&definition, &operand));
}

#[test]
fn a_ground_discarded_recursion_past_the_evaluation_budget_stays_open() {
    // A list of 300 elements takes one evaluation per element, past the 256 evaluations one atom
    // may lead to: the atom stays open, though `all` is defined there.
    let definition = recursive_discard_definition();
    let operand = format!("all{{}}(upto{{}}({}))", numeral(300));
    let (decided, _) = decide(&definition, &operand);
    assert_eq!(decided, defined(&definition, &operand));
}
