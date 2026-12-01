//! A match binds an element variable to one element of the subject pattern it meets: `X`
//! against a pattern `P` is `X ∈ P`, not `X = P`. Writing `P` in place of `X` wherever an instance
//! of the rule or equation uses `X` gives the same set only where `X` is used once, at a place
//! that every symbol application distributes over (`h(P)` is the union of `h(x)` over every `x`
//! of `P`). Where the instance uses `X` twice, `pair(P, P)` is the union of `pair(x, y)` over
//! every `x` and `y` of `P`, chosen independently, while the instance means `pair(x, x)`: the two
//! agree only where `P` denotes at most one element. A plain symbol (no attribute) denotes a
//! relation, so an application of it may denote several.

use k_rust_backend::{
    definition::BackendDefinition,
    fresh::FreshCounter,
    matching::{MatchMode, MatchResult, MissingFact, UndecidedReason, match_terms_in_definition},
    open_point::{OpenPoint, ReadingMode, ReadingScope},
    rewrite::{IndeterminateReason, Pattern, RewriteResult, rewrite_step},
    rule::Predicate,
    simplify::SimplificationOptions,
    term::Term,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{FUNCTIONAL_AXIOM, internal_term, unstopped::simplify};

/// Constructors `f`, `wrap` (one argument) and `pair` (two), a plain constant `g` (no
/// attribute), a function `h`, and `sentences` written after them.
fn text(sentences: &str) -> String {
    format!(
        r#"[]
    module MAIN
        sort SortS{{}} []
        symbol f{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol wrap{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol pair{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol g{{}}() : SortS{{}} []
        symbol h{{}}(SortS{{}}) : SortS{{}} [function{{}}(), functional{{}}()]
        {sentences}
    endmodule []"#
    )
}

/// The rule `f(X) => rhs`.
fn rule(rhs: &str) -> String {
    format!(
        r"axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(\top{{SortS{{}}}}(), f{{}}(X:SortS{{}})), \and{{SortS{{}}}}(\top{{SortS{{}}}}(), {rhs})) []"
    )
}

/// The equation `h(X) = rhs`.
fn equation(rhs: &str) -> String {
    format!(
        r#"axiom{{R}} \implies{{R}}(\top{{R}}(),
            \equals{{SortS{{}}, R}}(h{{}}(X:SortS{{}}), \and{{SortS{{}}}}({rhs}, \top{{SortS{{}}}}())))
            [label{{}}("h-eq"), simplification{{}}()]"#
    )
}

/// The one-value sentence (form F1) of `g`.
const G_ONE_VALUE: &str =
    r"axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(g{}(), V:SortS{})) []";

fn internalize(sentences: &[&str]) -> BackendDefinition {
    let syntax = parse_definition(&text(&sentences.join("\n        "))).expect("the text parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the text loads")
}

/// The step from `start` at `definition` on a path that states `g` defined (so the step, which
/// has no solver, does not stop at the definedness of the binding), and the terms it reaches.
fn step_from(definition: &BackendDefinition, start: &str) -> (RewriteResult, Vec<Term>) {
    let subject = Pattern {
        term: internal_term(definition, start),
        constraints: vec![Predicate::Ceil(internal_term(definition, "g{}()"))],
    };
    let step = rewrite_step(definition, &subject, &mut FreshCounter::default())
        .expect("the step is not stopped");
    let reached = match &step {
        RewriteResult::Finished(applied) => vec![applied.pattern.term.clone()],
        RewriteResult::Branch { branches, .. } => branches
            .iter()
            .map(|branch| branch.pattern.term.clone())
            .collect(),
        _ => Vec::new(),
    };
    (step, reached)
}

/// `f(X) => pair(X, X)` at `f(g)`: each element `x` of `g` steps to `pair(x, x)`, so the
/// successors are not `pair(g, g)`, which also holds `pair(x, y)` for two elements `x` and `y`
/// of `g`. No sentence states that `g` denotes at most one element, so the step withholds,
/// naming the missing fact, as the matcher does for a variable the left side writes twice.
#[test]
fn a_rule_using_its_variable_twice_needs_the_bound_terms_one_value() {
    let definition = internalize(&[&rule(r"pair{}(X:SortS{}, X:SortS{})")]);
    let (step, reached) = step_from(&definition, "f{}(g{}())");
    let RewriteResult::Indeterminate { reason, .. } = &step else {
        panic!("pair(g, g) is not the successor set of f(g): {step:#?}");
    };
    assert!(reached.is_empty());
    let IndeterminateReason::UnstatedFact { fact, .. } = reason else {
        panic!("the attempt names the missing fact: {reason:#?}");
    };
    assert_eq!(fact, &MissingFact::OneValue("g".into()));
}

/// The contrasts of [`a_rule_using_its_variable_twice_needs_the_bound_terms_one_value`]: with
/// `g`'s one value stated, `pair(g, g)` is the successor; with `X` used once, `wrap(g)` is the
/// union of `wrap(x)` over `g`'s elements, which is the successor set, one value or not.
#[test]
fn a_rule_binding_one_value_or_using_its_variable_once_steps_as_before() {
    let paired = rule(r"pair{}(X:SortS{}, X:SortS{})");
    let definition = internalize(&[&paired, G_ONE_VALUE]);
    let (step, reached) = step_from(&definition, "f{}(g{}())");
    assert_eq!(
        reached,
        [internal_term(&definition, "pair{}(g{}(), g{}())")],
        "{step:#?}"
    );

    let definition = internalize(&[&rule(r"wrap{}(X:SortS{})")]);
    let (step, reached) = step_from(&definition, "f{}(g{}())");
    assert_eq!(
        reached,
        [internal_term(&definition, "wrap{}(g{}())")],
        "{step:#?}"
    );
}

/// The equation `h(X) = pair(X, X)` at `h(g)`: its instances state `h(x) = pair(x, x)` for each
/// element `x` of `g`, which says nothing of `h(g)` being `pair(g, g)`. Without `g`'s one value
/// the equation is not applied. The contrast states `g`'s one value: `h(g)` is `pair(g, g)`.
#[test]
fn an_equation_using_its_variable_twice_needs_the_bound_terms_one_value() {
    let doubled = equation(r"pair{}(X:SortS{}, X:SortS{})");
    let definition = internalize(&[&doubled]);
    let input = internal_term(&definition, "h{}(g{}())");
    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the withheld equation leaves the subject");
    assert_eq!(result.term, input, "{result:#?}");
    assert!(result.applied_rules.is_empty(), "{result:#?}");

    let definition = internalize(&[&doubled, G_ONE_VALUE]);
    let input = internal_term(&definition, "h{}(g{}())");
    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the equation applies");
    assert_eq!(
        result.term,
        internal_term(&definition, "pair{}(g{}(), g{}())")
    );
    assert_eq!(result.applied_rules, ["h-eq"]);
}

/// `pair(X, X)` against `pair(k, k)`, where `k` is declared `functional{}()` alone: `k`
/// denotes at most one element only by kk:t397's reading `functional-axiom`, so the match rests
/// on it. A default run takes it and records it, and the match succeeds; a strict run stops at
/// `functional-attribute-meaning`, taking none; work outside every run withholds, naming the
/// fact. The contrast is `g` with its one value stated, which no reading is needed for.
#[test]
fn a_binding_used_twice_rests_on_the_functional_reading_of_its_term() {
    let functional = "symbol k{}() : SortS{} [functional{}()]";
    let definition = internalize(&[functional, G_ONE_VALUE]);
    let pattern = internal_term(&definition, "pair{}(X:SortS{}, X:SortS{})");
    let at = |constant: &str| {
        internal_term(
            &definition,
            &format!("pair{{}}({constant}{{}}(), {constant}{{}}())"),
        )
    };
    let matched = |constant: &str| {
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &at(constant))
    };

    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(matches!(matched("k"), MatchResult::Success(_)));
    assert_eq!(
        (scope.readings(), scope.opened()),
        (vec![FUNCTIONAL_AXIOM], None)
    );
    drop(scope);

    let scope = ReadingScope::enter(ReadingMode::Strict);
    let strict = matched("k");
    assert!(!matches!(strict, MatchResult::Success(_)), "{strict:?}");
    assert_eq!(
        (scope.readings(), scope.opened()),
        (
            Vec::new(),
            Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
        )
    );
    drop(scope);

    assert!(matches!(
        matched("k"),
        MatchResult::Undecided(UndecidedReason::UnstatedFact(fact))
            if fact == MissingFact::OneValue("k".into())
    ));

    let scope = ReadingScope::enter(ReadingMode::Strict);
    assert!(matches!(matched("g"), MatchResult::Success(_)));
    assert_eq!((scope.readings(), scope.opened()), (Vec::new(), None));
}

/// The rule `f(X) => pair(X, X)` at `f(k)`, `k` declared `functional{}()` alone: the step
/// rests on `functional-axiom` for `k`'s at most one element. A default run takes and records
/// it and steps to `pair(k, k)`; a strict run stops at `functional-attribute-meaning`.
#[test]
fn a_rule_using_its_variable_twice_rests_on_the_functional_reading_of_its_term() {
    let functional = "symbol k{}() : SortS{} [functional{}()]";
    let definition = internalize(&[functional, &rule(r"pair{}(X:SortS{}, X:SortS{})")]);
    let start = "f{}(k{}())";

    let scope = ReadingScope::enter(ReadingMode::Default);
    let (step, reached) = step_from(&definition, start);
    assert_eq!(
        reached,
        [internal_term(&definition, "pair{}(k{}(), k{}())")],
        "{step:#?}"
    );
    assert!(scope.readings().contains(&FUNCTIONAL_AXIOM));
    drop(scope);

    let scope = ReadingScope::enter(ReadingMode::Strict);
    let (step, reached) = step_from(&definition, start);
    assert!(reached.is_empty(), "{step:#?}");
    assert_eq!(
        (scope.readings(), scope.opened()),
        (
            Vec::new(),
            Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
        ),
        "{step:#?}"
    );
}

/// kk:t400-ctor-functional's reading `one-value`, as a scope records it.
const ONE_VALUE: k_rust_backend::open_point::ParameterReading =
    k_rust_backend::open_point::ParameterReading {
        parameter: "constructor-term-value-count",
        reading: "one-value",
    };

/// A constructor constant `c` with no one-value sentence (form F1): `c` has a value in both
/// readings of kk:t400-ctor-functional, so `c` is ceil-free, and at most one only under
/// `one-value`.
const BARE_CONSTRUCTOR: &str = "symbol c{}() : SortS{} [constructor{}()]";

/// The one-value sentences (form F1) of `f` and `pair`, so that only `c` rests on the reading.
const F_AND_PAIR_ONE_VALUE: &str = r"axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, f{}(K0:SortS{}))) []
        axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, pair{}(K0:SortS{}, K1:SortS{}))) []";

/// The function `hc`, declared total, so that its own value count rests on no reading, and the
/// equation `hc(X) = rhs`.
fn total_equation(rhs: &str) -> String {
    format!(
        r#"symbol hc{{}}(SortS{{}}) : SortS{{}} [function{{}}(), total{{}}()]
        axiom{{R}} \implies{{R}}(\top{{R}}(),
            \equals{{SortS{{}}, R}}(hc{{}}(X:SortS{{}}), \and{{SortS{{}}}}({rhs}, \top{{SortS{{}}}}())))
            [label{{}}("hc-eq"), simplification{{}}()]"#
    )
}

/// `f(X) => pair(X, X)` at `f(c)` and `hc(X) = pair(X, X)` at `hc(c)`: each instance uses `X`
/// twice, so it is the instance with `c` in place of `X` only where `c` denotes at most one
/// element, which only `one-value` states though `c` owes no definedness. The equation is an
/// equality, `hc(c) = pair(c, c)`, which rests on that: a default run takes the reading and
/// records it once, and the equation gives `pair(c, c)`; a strict run stops at
/// constructor-term-value-count, taking none; outside every run it is not used. The step is no
/// equality: `pair(c, c)` holds `pair(x, x)` at each element `x` of `c` in every reading, and a
/// step `a => b` states only that each successor is among `b`'s elements, so the step gives
/// `pair(c, c)` in every mode, asking nothing; the claim that each of its elements is reached
/// rests on the count, asked at the end the run reaches (ruling a8, which sites ask t400: the
/// end, not the step; `step_value_count`'s
/// `a_binding_the_right_side_writes_twice_owes_its_count_at_the_end_not_the_step`). With `c`'s
/// one-value sentence (form F1) written, the same: `c` is a constructor kk:t400's reader's test
/// selects, and under `at-least-one` that sentence states its at-least part alone, so its at most
/// one element is still t400's point (ruling a8 (1), `open_point::value_count_reading`).
#[test]
fn a_binding_used_twice_at_a_constructor_without_a_one_value_sentence_reads_one_value() {
    let paired = r"pair{}(X:SortS{}, X:SortS{})";
    let definition = internalize(&[
        BARE_CONSTRUCTOR,
        F_AND_PAIR_ONE_VALUE,
        &rule(paired),
        &total_equation(paired),
    ]);
    let both = internal_term(&definition, "pair{}(c{}(), c{}())");
    let input = internal_term(&definition, "hc{}(c{}())");

    let scope = ReadingScope::enter(ReadingMode::Default);
    let (step, reached) = step_from(&definition, "f{}(c{}())");
    assert_eq!(reached, std::slice::from_ref(&both), "{step:#?}");
    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the equation applies");
    assert_eq!(result.term, both, "{result:#?}");
    // The equation's reading, the step taking none.
    assert_eq!((scope.readings(), scope.opened()), (vec![ONE_VALUE], None));
    drop(scope);

    let scope = ReadingScope::enter(ReadingMode::Strict);
    let (step, reached) = step_from(&definition, "f{}(c{}())");
    assert_eq!(reached, std::slice::from_ref(&both), "{step:#?}");
    assert_eq!(
        (scope.readings(), scope.opened()),
        (Vec::new(), None),
        "{step:#?}"
    );
    drop(scope);
    let scope = ReadingScope::enter(ReadingMode::Strict);
    // The equation's evaluation stops there, naming the point, rather than leaving `hc(c)` as
    // though no equation applied.
    let result = simplify(&definition, &input, SimplificationOptions::default());
    assert!(
        matches!(
            &result,
            Err(k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. })
                if *points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
        ),
        "{result:#?}"
    );
    assert_eq!(
        (scope.readings(), scope.opened()),
        (
            Vec::new(),
            Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into())
        ),
        "{result:#?}"
    );
    drop(scope);

    let (step, reached) = step_from(&definition, "f{}(c{}())");
    assert_eq!(reached, std::slice::from_ref(&both), "{step:#?}");
    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the withheld equation leaves the subject");
    assert_eq!(result.term, input, "{result:#?}");

    let stated = format!(
        r"{BARE_CONSTRUCTOR}
        axiom{{R}} \exists{{R}}(V:SortS{{}}, \equals{{SortS{{}}, R}}(V:SortS{{}}, c{{}}())) []"
    );
    let definition = internalize(&[
        &stated,
        F_AND_PAIR_ONE_VALUE,
        &rule(paired),
        &total_equation(paired),
    ]);
    let input = internal_term(&definition, "hc{}(c{}())");
    let scope = ReadingScope::enter(ReadingMode::Strict);
    let (step, reached) = step_from(&definition, "f{}(c{}())");
    assert_eq!(
        reached,
        [internal_term(&definition, "pair{}(c{}(), c{}())")],
        "{step:#?}"
    );
    assert_eq!(
        (scope.readings(), scope.opened()),
        (Vec::new(), None),
        "{step:#?}"
    );
    drop(scope);
    let scope = ReadingScope::enter(ReadingMode::Strict);
    let result = simplify(&definition, &input, SimplificationOptions::default());
    assert!(
        matches!(
            &result,
            Err(k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. })
                if *points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
        ),
        "{result:#?}"
    );
    drop(scope);
}
