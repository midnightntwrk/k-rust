//! Matching against subject applications of `anywhere` productions (probe `stuckwrap.k`): such
//! an application is compared by its head and arguments only when no equation can rewrite any
//! of its instances; otherwise the pair stays in the remainder.

use k_rust_backend::{
    definition::BackendDefinition,
    matching::{MatchMode, MatchResult, match_terms_in_definition},
    simplify::SimplificationOptions,
    substitution::Substitution,
    term::{Sort, Term, Variable},
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, unstopped::simplify};

/// `wrap` carries the anywhere equation `wrap(s(z)) = wrap(z)` and `into` the anywhere equation
/// `into(s(X)) = addr(X)`, both emitted with `\in` binders as kompile emits anywhere rules; the
/// symbols also carry `injective`, as KORE from other frontends may declare it, which matching
/// must not rely on. `f` is a total function with the equation `f(wrap(z)) = done`. `wrap` and
/// `into` state their one value by the sentence kompile writes for a `functional` production, so
/// their rigid normal forms rest on no reading (with `functional{}()` alone they would rest on
/// kk:t397's `functional-axiom`, which these tests, read outside every run, do not take).
fn definition() -> BackendDefinition {
    definition_with("")
}

/// [`definition`] with `attribute` (a KORE attribute, or empty) added to the `into` equation
/// `into(s(N)) = addr(N)`.
fn definition_with(attribute: &str) -> BackendDefinition {
    internalize(&definition_source(attribute))
}

/// The same definition with the anywhere symbols declared without `injective`, as kompile
/// declares them: an anywhere equation may identify two applications with different arguments.
fn definition_without_injective() -> BackendDefinition {
    let source = definition_source("")
        .replace(
            "wrap{}(SortNat{}) : SortW{} [anywhere{}(), functional{}(), injective{}()]",
            "wrap{}(SortNat{}) : SortW{} [anywhere{}(), functional{}()]",
        )
        .replace(
            "into{}(SortNat{}) : SortW{} [anywhere{}(), functional{}(), injective{}()]",
            "into{}(SortNat{}) : SortW{} [anywhere{}(), functional{}()]",
        );
    assert_eq!(source.matches("anywhere{}(), functional{}()]").count(), 2);
    internalize(&source)
}

/// The text is kompile-shaped (anywhere rules with `\in` binders), so it takes kompile's F2/F3
/// for its constructors: `z`, `s(..)`, `addr(..)` and `done` are apart by a written sentence,
/// kk:t396 not being these tests' subject. `wrap` and `into` carry neither `function{}()` nor
/// `constructor{}()` and head equations that carry the axiom attribute `anywhere{}()` with no
/// requires clause, so a constructor against one of their applications no equation rewrites is
/// kk:t818-kore-anywhere-apart's pair ([`assert_decided_by_anywhere_row`]).
fn internalize(source: &str) -> BackendDefinition {
    let syntax = crate::support::with_constructor_axioms(
        parse_definition(source).expect("definition should parse"),
    );
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// Ruling a8, case (d), decided by kk:t818-kore-anywhere-apart's row `kore-anywhere-apart`: a
/// free constructor against an application of `wrap` or `into` at which no equation applies.
/// The congruence the anywhere equations generate relates no such normal form to a
/// constructor's term (`collapse` relates `wrap` terms alone, `into` relates `into(s(n))` to
/// `addr(n)` and nothing to `into(z)`), so under the row's default `congruence-apart` the two
/// share no element; under `written-only` they may. Outside every run the match is left open on
/// the row; a default run refutes it and records `congruence-apart`.
fn assert_decided_by_anywhere_row(result: impl Fn() -> MatchResult, context: &str) {
    let open = result();
    assert!(
        crate::support::open_on_anywhere_row(&open),
        "{context}, outside a run: {open:?}"
    );
    let scope = crate::support::default_run();
    let refuted = result();
    assert!(
        matches!(refuted, MatchResult::Failed(_)),
        "{context}, default run: {refuted:?}"
    );
    assert!(
        scope.readings().contains(&crate::support::CONGRUENCE_APART),
        "{context}: {:?}",
        scope.readings()
    );
}

/// The KORE text of [`definition_with`].
fn definition_source(attribute: &str) -> String {
    let attribute = if attribute.is_empty() {
        String::new()
    } else {
        format!(", {attribute}")
    };
    format!(
        r#"[]
            module MAIN
                sort SortNat{{}} []
                sort SortW{{}} []
                symbol z{{}}() : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol s{{}}(SortNat{{}}) : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol done{{}}() : SortW{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol addr{{}}(SortNat{{}}) : SortW{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol wrap{{}}(SortNat{{}}) : SortW{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
                symbol into{{}}(SortNat{{}}) : SortW{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
                symbol f{{}}(SortW{{}}) : SortW{{}} [function{{}}(), total{{}}()]
                axiom{{R}} \exists{{R}}(V:SortW{{}}, \equals{{SortW{{}}, R}}(V:SortW{{}}, wrap{{}}(X:SortNat{{}}))) []
                axiom{{R}} \exists{{R}}(V:SortW{{}}, \equals{{SortW{{}}, R}}(V:SortW{{}}, into{{}}(X:SortNat{{}}))) []
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \top{{R}}(),
                        \and{{R}}(\in{{SortNat{{}}, R}}(X0:SortNat{{}}, s{{}}(z{{}}())), \top{{R}}())
                    ),
                    \equals{{SortW{{}}, R}}(
                        wrap{{}}(X0:SortNat{{}}),
                        \and{{SortW{{}}}}(wrap{{}}(z{{}}()), \top{{SortW{{}}}}())
                    )
                ) [label{{}}("collapse"), anywhere{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \top{{R}}(),
                        \and{{R}}(\in{{SortNat{{}}, R}}(X0:SortNat{{}}, s{{}}(N:SortNat{{}})), \top{{R}}())
                    ),
                    \equals{{SortW{{}}, R}}(
                        into{{}}(X0:SortNat{{}}),
                        \and{{SortW{{}}}}(addr{{}}(N:SortNat{{}}), \top{{SortW{{}}}}())
                    )
                ) [label{{}}("into"), anywhere{{}}(){attribute}]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \top{{R}}(),
                        \and{{R}}(\in{{SortW{{}}, R}}(X0:SortW{{}}, wrap{{}}(z{{}}())), \top{{R}}())
                    ),
                    \equals{{SortW{{}}, R}}(
                        f{{}}(X0:SortW{{}}),
                        \and{{SortW{{}}}}(done{{}}(), \top{{SortW{{}}}}())
                    )
                ) [label{{}}("fhit")]
            endmodule []"#
    )
}

fn matching(mode: MatchMode, pattern: &str, subject: &str) -> MatchResult {
    let definition = definition();
    match_terms_in_definition(
        mode,
        &definition,
        &internal_term(&definition, pattern),
        &internal_term(&definition, subject),
    )
}

const MODES: [MatchMode; 3] = [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies];

/// Match `pattern` against `subject` below the root in every mode: in `Evaluate` mode the root
/// is the application an equation is tried on, so both sides are placed under `f`.
fn nested(mode: MatchMode, pattern: &str, subject: &str) -> MatchResult {
    if mode == MatchMode::Evaluate {
        matching(
            mode,
            &format!("f{{}}({pattern})"),
            &format!("f{{}}({subject})"),
        )
    } else {
        matching(mode, pattern, subject)
    }
}

/// `wrap(s(X))` equals `wrap(z)` at `X = z`, so no mode refutes the pattern `wrap(z)` on it; the
/// ground redex `wrap(s(z))` is not refuted either.
#[test]
fn an_anywhere_application_an_equation_reaches_is_not_refuted() {
    for mode in MODES {
        for subject in ["wrap{}(s{}(X:SortNat{}))", "wrap{}(s{}(z{}()))"] {
            let result = nested(mode, "wrap{}(z{}())", subject);
            assert!(
                matches!(result, MatchResult::Indeterminate { .. }),
                "{mode:?} {subject}: {result:?}"
            );
        }
    }
}

/// `wrap(X)` matches `wrap(z)` at `X = z` and at `X = s(z)`: the pair is not decomposed into the
/// binding-shaped remainder `z = X`, which would lose the second instance.
#[test]
fn an_anywhere_application_an_equation_reaches_is_not_decomposed() {
    for mode in MODES {
        let result = nested(mode, "wrap{}(z{}())", "wrap{}(X:SortNat{})");
        let MatchResult::Indeterminate { remainder, .. } = &result else {
            panic!("{mode:?}: {result:?}");
        };
        let definition = definition();
        assert_eq!(
            remainder,
            &[(
                internal_term(&definition, "wrap{}(z{}())"),
                internal_term(&definition, "wrap{}(X:SortNat{})"),
            )],
            "{mode:?}"
        );
    }
    // A pattern variable under the head is not bound through a subject that is not normal.
    let result = matching(
        MatchMode::Rewrite,
        "wrap{}(Y:SortNat{})",
        "wrap{}(s{}(X:SortNat{}))",
    );
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
}

/// Applications that no equation rewrites keep the constructor reading, ground or symbolic.
#[test]
fn instance_normal_anywhere_applications_are_decided() {
    for subject in ["wrap{}(s{}(s{}(X:SortNat{})))", "wrap{}(s{}(s{}(z{}())))"] {
        let result = matching(MatchMode::Rewrite, "wrap{}(z{}())", subject);
        assert!(
            matches!(result, MatchResult::Failed(_)),
            "{subject}: {result:?}"
        );
    }
    assert_eq!(
        matching(MatchMode::Rewrite, "wrap{}(z{}())", "wrap{}(z{}())"),
        MatchResult::Success(Substitution::new())
    );
    let definition = definition();
    assert_eq!(
        matching(
            MatchMode::Rewrite,
            "wrap{}(Y:SortNat{})",
            "wrap{}(s{}(s{}(X:SortNat{})))"
        ),
        MatchResult::Success(Substitution::from([(
            Variable::new("Y", Sort::simple("SortNat")),
            internal_term(&definition, "s{}(s{}(X:SortNat{}))"),
        )]))
    );
}

/// `into(s(X))` equals `addr(X)`, so a different constructor pattern head does not refute it:
/// the equation decides the head's value (ruling a8, case (a)). At an application no equation
/// rewrites, `into(z)` or `wrap(s(s(X)))`, no sentence states the anywhere production's value
/// apart from `addr`'s by a written axiom, and the absence of an applicable equation states
/// nothing: case (d), which kk:t818-kore-anywhere-apart's row decides (refuted under its default
/// `congruence-apart`, [`assert_decided_by_anywhere_row`]).
#[test]
fn a_different_constructor_head_is_decided_by_the_anywhere_row_against_a_normal_application() {
    for mode in MODES {
        let result = nested(mode, "addr{}(z{}())", "into{}(s{}(X:SortNat{}))");
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{mode:?}: {result:?}"
        );
    }
    for subject in ["into{}(z{}())", "wrap{}(s{}(s{}(X:SortNat{})))"] {
        assert_decided_by_anywhere_row(
            || matching(MatchMode::Rewrite, "addr{}(z{}())", subject),
            subject,
        );
    }
}

/// Equation matching (probe `awf.k`): `f(wrap(z))` is not refuted on `f(wrap(s(X)))`, so the
/// `owise` equation cannot fire there, and is refuted on `f(wrap(s(s(X))))`. The equation's own
/// root is compared as it stands: the anywhere equation applies to the redex it names.
#[test]
fn equation_matching_compares_arguments_by_value_and_the_root_as_written() {
    let result = matching(
        MatchMode::Evaluate,
        "f{}(wrap{}(z{}()))",
        "f{}(wrap{}(s{}(X:SortNat{})))",
    );
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
    let result = matching(
        MatchMode::Evaluate,
        "f{}(wrap{}(z{}()))",
        "f{}(wrap{}(s{}(s{}(X:SortNat{}))))",
    );
    assert!(matches!(result, MatchResult::Failed(_)), "{result:?}");
    assert_eq!(
        matching(
            MatchMode::Evaluate,
            "f{}(wrap{}(z{}()))",
            "f{}(wrap{}(z{}()))"
        ),
        MatchResult::Success(Substitution::new())
    );
    // The redex `wrap(s(z))` is not a normal form, yet an equation headed by `wrap` is tried
    // on it as written.
    let definition = definition();
    assert_eq!(
        matching(
            MatchMode::Evaluate,
            "wrap{}(s{}(N:SortNat{}))",
            "wrap{}(s{}(z{}()))"
        ),
        MatchResult::Success(Substitution::from([(
            Variable::new("N", Sort::simple("SortNat")),
            internal_term(&definition, "z{}()"),
        )]))
    );
    let result = matching(
        MatchMode::Evaluate,
        "wrap{}(s{}(z{}()))",
        "wrap{}(s{}(s{}(X:SortNat{})))",
    );
    assert!(matches!(result, MatchResult::Failed(_)), "{result:?}");
}

/// Equation matching reads the ground pattern `wrap(z)` of `fhit`, a normal form (`collapse`
/// rewrites only `wrap(s(z))`), as the value it denotes, as it reads an equal subject: against
/// a constructor root it is read in either orientation as an anywhere application no equation
/// rewrites, ruling a8's case (d), which kk:t818-kore-anywhere-apart's row decides apart from
/// `addr(z)` and `done` ([`assert_decided_by_anywhere_row`]). An implication pattern stays read up to
/// equations (Q7), and `wrap(s(z))`, which `collapse` rewrites, is no normal form to read: the
/// equation decides it (case (a)).
#[test]
fn equation_matching_reads_a_ground_normal_form_pattern_as_its_value() {
    for (pattern, subject) in [
        ("f{}(wrap{}(z{}()))", "f{}(addr{}(z{}()))"),
        ("f{}(addr{}(z{}()))", "f{}(wrap{}(z{}()))"),
        ("f{}(wrap{}(z{}()))", "f{}(done{}())"),
    ] {
        assert_decided_by_anywhere_row(
            || matching(MatchMode::Evaluate, pattern, subject),
            &format!("{pattern} against {subject}"),
        );
    }
    let result = nested(MatchMode::Implies, "wrap{}(z{}())", "addr{}(z{}())");
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
    let result = matching(
        MatchMode::Evaluate,
        "f{}(wrap{}(s{}(z{}())))",
        "f{}(addr{}(z{}()))",
    );
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
}

fn simplified(definition: &BackendDefinition, source: &str) -> Term {
    simplify(
        definition,
        &internal_term(definition, source),
        SimplificationOptions::default(),
    )
    .expect("the term should simplify")
    .term
}

/// A normal form the simplifier certified (its `evaluated` bit) keeps its head without the
/// equation scan: rewrite and implication matching refute different arguments (`z` against
/// `s(s(z))`, apart by the written F2), and a pattern variable binds through it, exactly as for
/// the unsimplified instance-normal term. A different constructor head on it is ruling a8's case
/// (d): certification says no equation applies, which states nothing of the value by itself;
/// kk:t818-kore-anywhere-apart's row decides it ([`assert_decided_by_anywhere_row`]).
#[test]
fn a_certified_normal_form_is_decided_by_its_head_and_arguments() {
    let definition = definition();
    let subject = simplified(&definition, "wrap{}(s{}(s{}(z{}())))");
    assert!(subject.attributes().evaluated);
    assert_decided_by_anywhere_row(
        || {
            match_terms_in_definition(
                MatchMode::Rewrite,
                &definition,
                &internal_term(&definition, "addr{}(z{}())"),
                &subject,
            )
        },
        "addr(z) against the certified wrap(s(s(z)))",
    );
    for mode in [MatchMode::Rewrite, MatchMode::Implies] {
        let result = match_terms_in_definition(
            mode,
            &definition,
            &internal_term(&definition, "wrap{}(z{}())"),
            &subject,
        );
        assert!(
            matches!(result, MatchResult::Failed(_)),
            "{mode:?}: {result:?}"
        );
        assert_eq!(
            match_terms_in_definition(
                mode,
                &definition,
                &internal_term(&definition, "wrap{}(Y:SortNat{})"),
                &subject,
            ),
            MatchResult::Success(Substitution::from([(
                Variable::new("Y", Sort::simple("SortNat")),
                internal_term(&definition, "s{}(s{}(z{}()))"),
            )]))
        );
    }
}

/// With `into` marked `symbolic`, the evaluator does not rewrite the ground `into(s(z))`, but
/// the equation still makes it equal to `addr(z)`. The simplifier does not certify it, so
/// matching falls back to the equation scan and does not refute `addr(z)` on it.
#[test]
fn an_uncertified_simplifier_fixed_point_is_not_refuted() {
    let definition = definition_with("symbolic{}()");
    let subject = simplified(&definition, "into{}(s{}(z{}()))");
    assert_eq!(subject, internal_term(&definition, "into{}(s{}(z{}()))"));
    assert!(!subject.attributes().evaluated);
    let result = match_terms_in_definition(
        MatchMode::Rewrite,
        &definition,
        &internal_term(&definition, "addr{}(z{}())"),
        &subject,
    );
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
}

/// Whether an instance-normal anywhere application is compared by its arguments does not depend
/// on the `injective` attribute, in any mode: its head is the head of the normal form it denotes.
#[test]
fn instance_normal_anywhere_applications_decompose_without_injective() {
    let definition = definition_without_injective();
    let run = |mode: MatchMode, pattern: &str, subject: &str| {
        let (pattern, subject) = if mode == MatchMode::Evaluate {
            (format!("f{{}}({pattern})"), format!("f{{}}({subject})"))
        } else {
            (pattern.to_owned(), subject.to_owned())
        };
        match_terms_in_definition(
            mode,
            &definition,
            &internal_term(&definition, &pattern),
            &internal_term(&definition, &subject),
        )
    };
    for mode in MODES {
        assert_eq!(
            run(mode, "wrap{}(Y:SortNat{})", "wrap{}(s{}(s{}(X:SortNat{})))"),
            MatchResult::Success(Substitution::from([(
                Variable::new("Y", Sort::simple("SortNat")),
                internal_term(&definition, "s{}(s{}(X:SortNat{}))"),
            )])),
            "{mode:?}"
        );
        let result = run(mode, "wrap{}(z{}())", "wrap{}(s{}(s{}(X:SortNat{})))");
        assert!(
            matches!(result, MatchResult::Failed(_)),
            "{mode:?}: {result:?}"
        );
        let result = run(mode, "wrap{}(z{}())", "wrap{}(s{}(X:SortNat{}))");
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{mode:?}: {result:?}"
        );
    }
    // The root of an equation is still tried on the redex it names.
    assert_eq!(
        match_terms_in_definition(
            MatchMode::Evaluate,
            &definition,
            &internal_term(&definition, "wrap{}(s{}(N:SortNat{}))"),
            &internal_term(&definition, "wrap{}(s{}(z{}()))"),
        ),
        MatchResult::Success(Substitution::from([(
            Variable::new("N", Sort::simple("SortNat")),
            internal_term(&definition, "z{}()"),
        )]))
    );
}

/// A kompile-shaped text whose anywhere production `seq` nests itself in its equation's left
/// side, `seq(seq(S1, a), S3) = seq(S1, S3)`, beside the constructors `a`, `b`, `c` and the
/// total function `f`. `seq` carries neither `function{}()` nor `constructor{}()`, and its
/// equation carries `anywhere{}()` with no requires clause, so it is a production
/// kk:t818-kore-anywhere-apart (7) speaks of.
fn nested_anywhere_definition() -> BackendDefinition {
    internalize(
        r#"[]
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}(), functional{}()]
                symbol b{}() : SortS{} [constructor{}(), functional{}()]
                symbol c{}() : SortS{} [constructor{}(), functional{}()]
                symbol seq{}(SortS{}, SortS{}) : SortS{} [anywhere{}(), functional{}()]
                symbol f{}(SortS{}) : SortS{} [function{}(), total{}()]
                axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, seq{}(X:SortS{}, Y:SortS{}))) []
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(
                            \in{SortS{}, R}(X0:SortS{}, seq{}(S1:SortS{}, a{}())),
                            \and{R}(\in{SortS{}, R}(X1:SortS{}, S3:SortS{}), \top{R}())
                        )
                    ),
                    \equals{SortS{}, R}(
                        seq{}(X0:SortS{}, X1:SortS{}),
                        \and{SortS{}}(seq{}(S1:SortS{}, S3:SortS{}), \top{SortS{}}())
                    )
                ) [label{}("absorb"), anywhere{}()]
            endmodule []"#,
    )
}

/// The ground `seq(b, a)` written in an equation's left side is a normal form only under
/// kk:t818-kore-anywhere-apart's `congruence-apart`: the equation's left side
/// `seq(seq(S1, a), S3)` misses it only by the constructor `b` against the production `seq`,
/// whose congruence relates no `seq` term to a constructor's (t818 (7)). So the load, which takes
/// no reading, records no token of it, and in a run the pattern is read as the subject `seq(b,
/// a)` is, by the run's scan, which asks the row. Against the constructor `c`, outside a run the
/// match is not refuted; a default run refutes it and records `congruence-apart`; a strict run,
/// which takes no reading, does not refute it, and one granted `congruence-apart` by name
/// refutes it and records that reading alone: the refutation rests on the row and on nothing
/// else.
#[test]
fn a_ground_nested_anywhere_pattern_is_apart_from_a_constructor_under_congruence_apart() {
    let definition = nested_anywhere_definition();
    let evaluate = |subject: &str| {
        match_terms_in_definition(
            MatchMode::Evaluate,
            &definition,
            &internal_term(&definition, "f{}(seq{}(b{}(), a{}()))"),
            &internal_term(&definition, &format!("f{{}}({subject})")),
        )
    };
    let outside = evaluate("c{}()");
    assert!(
        !matches!(outside, MatchResult::Failed(_)),
        "outside a run: {outside:?}"
    );
    {
        let scope = crate::support::default_run();
        let refuted = evaluate("c{}()");
        assert!(
            matches!(refuted, MatchResult::Failed(_)),
            "default run: {refuted:?}"
        );
        assert!(
            scope.readings().contains(&crate::support::CONGRUENCE_APART),
            "{:?}",
            scope.readings()
        );
    }
    {
        let scope = k_rust_backend::open_point::ReadingScope::enter(
            k_rust_backend::open_point::ReadingMode::Strict,
        );
        let strict = evaluate("c{}()");
        assert!(
            !matches!(strict, MatchResult::Failed(_)),
            "strict run: {strict:?}"
        );
        assert!(scope.readings().is_empty(), "{:?}", scope.readings());
    }
    let scope = k_rust_backend::open_point::ReadingScope::enter_named(
        k_rust_backend::open_point::ReadingMode::Strict,
        k_rust_backend::open_point::NamedReadings::from_ids(&[
            "kk:t818-kore-anywhere-apart#congruence-apart",
        ])
        .expect("the reading id resolves"),
    );
    let granted = evaluate("c{}()");
    assert!(
        matches!(granted, MatchResult::Failed(_)),
        "strict run granted congruence-apart: {granted:?}"
    );
    assert_eq!(scope.readings(), [crate::support::CONGRUENCE_APART]);
}
