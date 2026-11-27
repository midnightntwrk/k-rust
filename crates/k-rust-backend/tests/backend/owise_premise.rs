//! The premise written before an `owise` function equation's `requires`
//! (`\and(X, \and(REQ, binders))`) is a conjunct of the equation's antecedent and is kept
//! (`owise_premise`): where it states exactly that no executable sibling applies, the function's
//! order decides it, the equation being tried after every sibling group (a sibling of a number
//! above 200 included, kk:t211-eq-owise-prio250); any other premise is evaluated as written. An
//! `owise` equation beside a non-executable sibling its premise does not exclude meets the open
//! point equation-nonexecutable-beside-owise (kk:t214-eq-nonexec-owise) where that sibling may
//! match: a strict run stops there, and a default-mode run takes `in-order`, records it, and
//! the owise equation states nothing; where the sibling cannot match it runs on in both modes.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::open_point::{OpenPoint, ReadingMode, ReadingScope};
use k_rust_backend::rewrite::{ExecutionOptions, HaltReason, IndeterminateReason, Pattern};
use k_rust_backend::rule::{ClassifiedAxiom, Predicate, PremiseReading};
use k_rust_backend::simplify::{SimplificationError, SimplificationOptions};
use k_rust_backend::smt::NoSolver;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{
    internal_term,
    unstopped::{simplify, simplify_predicate_with_solver},
};

const MODES: [ReadingMode; 2] = [ReadingMode::Default, ReadingMode::Strict];

/// A definition of module `M` at the one sort `SortS{}`: the constructor constants `Lbla` to
/// `Lbld`, `Lblone` and `Lbltwo`, the function `Lblf` of `arity` arguments, the rewrite axiom
/// d => `start`, and `axioms`.
fn definition(arity: usize, start: &str, axioms: &[String]) -> BackendDefinition {
    let mut text = String::from("[]\nmodule M\n  sort SortS{} []\n");
    for constant in ["Lbla", "Lblb", "Lblc", "Lbld", "Lblone", "Lbltwo"] {
        text.push_str(&format!(
            "  symbol {constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
        ));
    }
    let arguments = vec!["SortS{}"; arity].join(", ");
    text.push_str(&format!(
        "  symbol Lblf{{}}({arguments}) : SortS{{}} [function{{}}()]\n"
    ));
    text.push_str(&format!(
        "  axiom{{}} \\rewrites{{SortS{{}}}}(\\and{{SortS{{}}}}(\\top{{SortS{{}}}}(), Lbld{{}}()), \\and{{SortS{{}}}}(\\top{{SortS{{}}}}(), {start})) [label{{}}(\"start\")]\n"
    ));
    for axiom in axioms {
        text.push_str("  ");
        text.push_str(axiom);
        text.push('\n');
    }
    text.push_str("endmodule []\n");
    BackendDefinition::internalize(&parse_definition(&text).expect("the text parses"), "M")
        .expect("the text loads")
}

/// The binders `X0 ∈ patterns[0]`, ... of an equation, ending in `\top`.
fn binders(patterns: &[&str]) -> String {
    patterns
        .iter()
        .enumerate()
        .rev()
        .fold(r"\top{R}()".to_owned(), |rest, (index, pattern)| {
            format!(r"\and{{R}}(\in{{SortS{{}}, R}}(X{index}:SortS{{}}, {pattern}), {rest})")
        })
}

/// The equation `f(X0, ..) = result` under the binders `patterns`, with `premise` written before
/// its `requires` (`\top`) where one is given.
fn equation(premise: Option<&str>, patterns: &[&str], result: &str, attributes: &str) -> String {
    let head = (0..patterns.len())
        .map(|index| format!("X{index}:SortS{{}}"))
        .collect::<Vec<_>>()
        .join(", ");
    let antecedent = format!(r"\and{{R}}(\top{{R}}(), {})", binders(patterns));
    let antecedent = match premise {
        Some(premise) => format!(r"\and{{R}}({premise}, {antecedent})"),
        None => antecedent,
    };
    format!(
        r"axiom{{R}} \implies{{R}}({antecedent}, \equals{{SortS{{}}, R}}(Lblf{{}}({head}), \and{{SortS{{}}}}({result}, \top{{SortS{{}}}}()))) [{attributes}]"
    )
}

/// The premise kompile writes for an `owise` equation of `f` of one argument beside the
/// siblings whose binder patterns are `siblings`: no sibling applies,
/// `\not(\or(\exists Y. \and(\top, \and(X0 ∈ Y', \top)), .., \bottom))`, with each sibling's
/// variable `Y` renamed and bound.
fn negated_siblings(siblings: &[(&str, &str)]) -> String {
    let disjuncts =
        siblings
            .iter()
            .rev()
            .fold(r"\bottom{R}()".to_owned(), |rest, (bound, pattern)| {
                let body = format!(r"\and{{R}}(\top{{R}}(), {})", binders(&[pattern]));
                let disjunct = if bound.is_empty() {
                    body
                } else {
                    format!(r"\exists{{R}}({bound}, {body})")
                };
                format!(r"\or{{R}}({disjunct}, {rest})")
            });
    format!(r"\not{{R}}({disjuncts})")
}

/// `source` simplified in `definition` inside a reading scope of `mode`.
fn simplified(
    definition: &BackendDefinition,
    source: &str,
    mode: ReadingMode,
) -> Result<(String, Vec<String>), SimplificationError> {
    let _scope = ReadingScope::enter(mode);
    simplify(
        definition,
        &internal_term(definition, source),
        SimplificationOptions::default(),
    )
    .map(|result| (format!("{:?}", result.term), result.applied_rules.to_vec()))
}

/// How the load read the premise of the equation labelled `label` (`None` without one).
fn reading(definition: &BackendDefinition, label: &str) -> Option<PremiseReading> {
    definition
        .classified_axioms()
        .iter()
        .find_map(|axiom| match axiom {
            ClassifiedAxiom::Function {
                premise,
                attributes,
                ..
            } if attributes.label.as_deref() == Some(label) => {
                Some(premise.as_ref().map(|premise| premise.reading))
            }
            _ => None,
        })
        .expect("the equation is loaded")
}

fn printed(definition: &BackendDefinition, source: &str) -> String {
    format!("{:?}", internal_term(definition, source))
}

/// The leaves of the run from d in `mode`, two steps deep: each leaf's term as the internal term
/// prints, and the open point it halted at, if it did.
fn run(definition: &BackendDefinition, mode: ReadingMode) -> Vec<(String, Option<OpenPoint>)> {
    run_from(definition, "Lbld{}()", mode)
        .into_iter()
        .map(|(term, point, _)| (term, point))
        .collect()
}

/// The run from `source` in default mode at kk:t214-eq-nonexec-owise's point, where an owise
/// equation applies and a non-executable sibling may: the run takes the default `in-order`, so
/// the owise equation states nothing and the application is kept unevaluated (the sibling's own
/// value is not computed). It records the reading by its id on its leaves and stops at no open
/// point; with no solver each leaf is indeterminate (with one, whether a leaf can end stuck or
/// final holding the kept application is not checked here).
fn assert_reads_in_order(definition: &BackendDefinition, source: &str) {
    let subject = Pattern {
        term: internal_term(definition, source),
        constraints: Vec::new(),
    };
    let result = crate::support::execute_checking_explore(
        definition,
        subject,
        ExecutionOptions {
            max_depth: 2,
            reading_mode: ReadingMode::Default,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    );
    let point = OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE;
    let mut ids = std::collections::BTreeSet::new();
    for leaf in &result.leaves {
        assert!(
            matches!(&leaf.halt_reason, HaltReason::Indeterminate(reason)
                if !matches!(reason, IndeterminateReason::OpenPoint { .. })),
            "{source}: {:?}",
            leaf.halt_reason
        );
        for reading in leaf.readings() {
            ids.insert(point.parameter().reading_id(reading.reading));
            assert_eq!(reading.parameter, point.parameter, "{source}");
        }
    }
    assert_eq!(
        ids.into_iter().collect::<Vec<_>>(),
        ["kk:t214-eq-nonexec-owise#in-order"],
        "{source}"
    );
}

/// [`run`] from `source`, with each leaf's halt reason as it prints.
fn run_from(
    definition: &BackendDefinition,
    source: &str,
    mode: ReadingMode,
) -> Vec<(String, Option<OpenPoint>, String)> {
    let subject = Pattern {
        term: internal_term(definition, source),
        constraints: Vec::new(),
    };
    crate::support::execute_checking_explore(
        definition,
        subject,
        ExecutionOptions {
            max_depth: 2,
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves
    .iter()
    .map(|leaf| {
        (
            format!("{:?}", leaf.pattern.term),
            match &leaf.halt_reason {
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { point, .. }) => {
                    Some(*point)
                }
                _ => None,
            },
            format!("{:?}", leaf.halt_reason),
        )
    })
    .collect()
}

/// c60's text (kk:t211-eq-owise-prio250's shape): f(X) = X with priority 250 beside
/// f(_) = c [owise], whose premise is kompile's, the negation of the sibling's applicability.
fn above_two_hundred() -> BackendDefinition {
    definition(
        1,
        "Lblf{}(Lbla{}())",
        &[
            equation(
                None,
                &["VarX:SortS{}"],
                "VarX:SortS{}",
                r#"label{}("sibling"), priority{}("250")"#,
            ),
            equation(
                Some(&negated_siblings(&[("VarG:SortS{}", "VarG:SortS{}")])),
                &["VarO:SortS{}"],
                "Lblc{}()",
                r#"label{}("otherwise"), owise{}()"#,
            ),
        ],
    )
}

/// The premise holds nowhere (the sibling applies at every argument), so the owise equation
/// states nothing and f(a) = a by the sibling of 250, as c60 ends out(3): in both modes, by
/// simplification and by a run from d.
#[test]
fn an_owise_equation_beside_a_sibling_above_200_gives_the_siblings_value() {
    let definition = above_two_hundred();
    assert_eq!(
        reading(&definition, "otherwise"),
        Some(PremiseReading::Discharged {
            after_siblings: true
        })
    );
    let a = printed(&definition, "Lbla{}()");
    for mode in MODES {
        assert_eq!(
            simplified(&definition, "Lblf{}(Lbla{}())", mode).expect("not stopped"),
            (a.clone(), vec!["sibling".to_owned()]),
            "{mode:?}"
        );
        assert_eq!(run(&definition, mode), [(a.clone(), None)], "{mode:?}");
    }
}

/// kk:t248-owise-beside-prio200's shape: a sibling of 200, named by the premise, is tried before
/// the owise equation, and where it is refuted the owise equation applies.
#[test]
fn an_owise_equation_beside_a_named_sibling_of_200_is_tried_after_it() {
    let definition = definition(
        1,
        "Lblf{}(Lbla{}())",
        &[
            equation(
                None,
                &["Lbla{}()"],
                "Lblb{}()",
                r#"label{}("sibling"), priority{}("200")"#,
            ),
            equation(
                Some(&negated_siblings(&[("", "Lbla{}()")])),
                &["VarO:SortS{}"],
                "Lblc{}()",
                r#"label{}("otherwise"), owise{}()"#,
            ),
        ],
    );
    for mode in MODES {
        assert_eq!(
            simplified(&definition, "Lblf{}(Lbla{}())", mode).expect("not stopped"),
            (printed(&definition, "Lblb{}()"), vec!["sibling".to_owned()]),
            "{mode:?}"
        );
        assert_eq!(
            simplified(&definition, "Lblf{}(Lblb{}())", mode).expect("not stopped"),
            (
                printed(&definition, "Lblc{}()"),
                vec!["otherwise".to_owned()]
            ),
            "{mode:?}"
        );
    }
}

/// A sibling of 250 at a, f(a) = b, beside the owise equation f(_) = c whose premise is the
/// sibling's negated applicability. At f(V), V a variable, whether the sibling applies is
/// undecided (it applies exactly where V is a), so the premise is undecided and the owise
/// equation must not apply: the application stays, in both modes. At f(b) the sibling is refuted
/// and the owise equation applies.
#[test]
fn an_undecided_sibling_keeps_the_owise_equation_from_applying() {
    let definition = definition(
        1,
        "Lblf{}(Lbla{}())",
        &[
            equation(
                None,
                &["Lbla{}()"],
                "Lblb{}()",
                r#"label{}("sibling"), priority{}("250")"#,
            ),
            equation(
                Some(&negated_siblings(&[("", "Lbla{}()")])),
                &["VarO:SortS{}"],
                "Lblc{}()",
                r#"label{}("otherwise"), owise{}()"#,
            ),
        ],
    );
    for mode in MODES {
        let (term, applied) =
            simplified(&definition, "Lblf{}(VarV:SortS{})", mode).expect("not stopped");
        assert_eq!(
            term,
            printed(&definition, "Lblf{}(VarV:SortS{})"),
            "{mode:?}"
        );
        assert!(applied.is_empty(), "{mode:?}: {applied:?}");
        let leaves = run_from(&definition, "Lblf{}(VarV:SortS{})", mode);
        // The run's one leaf keeps the application unevaluated, and the run ends inconclusive
        // there (this build's run has no solver to decide whether d's rule applies to f(V)).
        assert_eq!(leaves.len(), 1, "{mode:?}: {leaves:?}");
        assert!(
            leaves[0].2.starts_with("Indeterminate"),
            "{mode:?}: {leaves:?}"
        );
        assert_eq!(
            leaves[0].0,
            printed(&definition, "Lblf{}(VarV:SortS{})"),
            "{mode:?}"
        );
        assert_eq!(
            simplified(&definition, "Lblf{}(Lblb{}())", mode).expect("not stopped"),
            (
                printed(&definition, "Lblc{}()"),
                vec!["otherwise".to_owned()]
            ),
            "{mode:?}"
        );
    }
}

/// As above with the sibling's condition in its `requires`: f(X) = b requires X = a, at 250. At
/// f(V) the sibling matches and its `requires` is undecided, so the premise is undecided and the
/// owise equation does not apply, in both modes; at f(b) the `requires` is refuted and the owise
/// equation applies.
#[test]
fn an_undecided_sibling_requires_keeps_the_owise_equation_from_applying() {
    let sibling = r#"axiom{R} \implies{R}(\and{R}(\equals{SortS{}, R}(VarX:SortS{}, Lbla{}()), \and{R}(\in{SortS{}, R}(X0:SortS{}, VarX:SortS{}), \top{R}())), \equals{SortS{}, R}(Lblf{}(X0:SortS{}), \and{SortS{}}(Lblb{}(), \top{SortS{}}()))) [label{}("sibling"), priority{}("250")]"#;
    let premise = r"\not{R}(\or{R}(\exists{R}(VarG:SortS{}, \and{R}(\equals{SortS{}, R}(VarG:SortS{}, Lbla{}()), \and{R}(\in{SortS{}, R}(X0:SortS{}, VarG:SortS{}), \top{R}()))), \bottom{R}()))";
    let definition = definition(
        1,
        "Lblf{}(Lbla{}())",
        &[
            sibling.to_owned(),
            equation(
                Some(premise),
                &["VarO:SortS{}"],
                "Lblc{}()",
                r#"label{}("otherwise"), owise{}()"#,
            ),
        ],
    );
    for mode in MODES {
        let (term, applied) =
            simplified(&definition, "Lblf{}(VarV:SortS{})", mode).expect("not stopped");
        assert_eq!(
            term,
            printed(&definition, "Lblf{}(VarV:SortS{})"),
            "{mode:?}"
        );
        assert!(applied.is_empty(), "{mode:?}: {applied:?}");
        let leaves = run_from(&definition, "Lblf{}(VarV:SortS{})", mode);
        assert_eq!(leaves.len(), 1, "{mode:?}: {leaves:?}");
        assert!(
            leaves[0].2.starts_with("Indeterminate"),
            "{mode:?}: {leaves:?}"
        );
        assert_eq!(
            leaves[0].0,
            printed(&definition, "Lblf{}(VarV:SortS{})"),
            "{mode:?}"
        );
        assert_eq!(
            simplified(&definition, "Lblf{}(Lbla{}())", mode).expect("not stopped"),
            (printed(&definition, "Lblb{}()"), vec!["sibling".to_owned()]),
            "{mode:?}"
        );
        assert_eq!(
            simplified(&definition, "Lblf{}(Lblb{}())", mode).expect("not stopped"),
            (
                printed(&definition, "Lblc{}()"),
                vec!["otherwise".to_owned()]
            ),
            "{mode:?}"
        );
    }
}

/// kk:t129-setvar-owise's text: f(@S, @S) = one beside f(_, _) = two [owise], whose premise,
/// `\not(\exists G. X0 ∈ G ∧ X1 ∈ G)` with G an element variable, names no sibling (the sibling
/// binds a set variable). The premise is kept and evaluated as written; it is never dropped: at
/// f(a, a) it is false (a is one element equal to both arguments), and the owise equation does
/// not apply there. The evaluator does not decide `\exists G. X0 ∈ G ∧ X1 ∈ G` at either
/// argument tuple, so the owise equation applies at neither. At the ground application f(a, b)
/// the premise is undecided (t129's text: the set-variable equation's matching is undecided too),
/// so a run stops there in both modes (`UndecidedPremise`), never reading the unevaluated
/// application as the function's value; work no run answers with keeps it.
#[test]
fn a_premise_that_names_no_sibling_is_evaluated_as_written() {
    let premise = r"\not{R}(\or{R}(\exists{R}(VarG:SortS{}, \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X0:SortS{}, VarG:SortS{}), \and{R}(\in{SortS{}, R}(X1:SortS{}, VarG:SortS{}), \top{R}())))), \bottom{R}()))";
    let sets = definition(
        2,
        "Lblf{}(Lbla{}(), Lblb{}())",
        &[
            equation(
                None,
                &["@VarS:SortS{}", "@VarS:SortS{}"],
                "Lblone{}()",
                r#"label{}("sets")"#,
            ),
            equation(
                Some(premise),
                &["VarA:SortS{}", "VarB:SortS{}"],
                "Lbltwo{}()",
                r#"label{}("otherwise"), owise{}()"#,
            ),
        ],
    );
    let alone = definition(
        2,
        "Lblf{}(Lbla{}(), Lblb{}())",
        &[equation(
            Some(premise),
            &["VarA:SortS{}", "VarB:SortS{}"],
            "Lbltwo{}()",
            r#"label{}("otherwise"), owise{}()"#,
        )],
    );
    assert_eq!(reading(&sets, "otherwise"), Some(PremiseReading::Evaluated));
    assert_eq!(
        reading(&alone, "otherwise"),
        Some(PremiseReading::Evaluated)
    );
    let undecided = |definition: &BackendDefinition, source: &str, mode: ReadingMode| {
        assert!(
            matches!(
                simplified(definition, source, mode),
                Err(SimplificationError::UndecidedPremise { .. })
            ),
            "{mode:?} {source}"
        );
    };
    for mode in MODES {
        // t129's text. At f(a, a) the first equation applies (@S = {a}), before the owise one.
        // At f(a, b) the text has no model (its ruling); the evaluator decides neither the set
        // variable's matching nor the premise: the run stops.
        assert_eq!(
            simplified(&sets, "Lblf{}(Lbla{}(), Lbla{}())", mode)
                .expect("not stopped")
                .1,
            ["sets"]
        );
        undecided(&sets, "Lblf{}(Lbla{}(), Lblb{}())", mode);
        // The owise equation alone. Its premise is never dropped (dropped, it would give two at
        // both tuples); the evaluator does not decide `\exists G. a ∈ G ∧ b ∈ G`, nor at f(a, a),
        // so the run stops at both.
        undecided(&alone, "Lblf{}(Lbla{}(), Lbla{}())", mode);
        undecided(&alone, "Lblf{}(Lbla{}(), Lblb{}())", mode);
        // A run from d to f(a, b) ends there inconclusive: no leaf holds f(a, b) as a value.
        for definition in [&sets, &alone] {
            let leaves = run_from(definition, "Lbld{}()", mode);
            assert!(
                leaves
                    .iter()
                    .all(|(_, _, halt)| halt.starts_with("Simplification(UndecidedPremise")),
                "{mode:?}: {leaves:?}"
            );
        }
    }
    // Outside a run the point is withheld: the application stays.
    let kept = simplify(
        &alone,
        &internal_term(&alone, "Lblf{}(Lbla{}(), Lblb{}())"),
        SimplificationOptions::default(),
    )
    .expect("work no run answers with keeps the application");
    assert!(kept.applied_rules.is_empty(), "{:?}", kept.applied_rules);
}

/// The function g over Int with a non-executable g(1) = 5 beside the owise g(_) = 0 (premise
/// `\not(\bottom)`), and the rewrite axiom c => b requires `\ceil(g(n))` for the literal
/// `argument` n.
fn deferred_definition(argument: &str) -> BackendDefinition {
    let text = format!(
        r#"[] module M
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortS{{}} []
  symbol Lblb{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblg{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
  axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, \dv{{SortInt{{}}}}("1")), \top{{R}}())), \equals{{SortInt{{}}, R}}(Lblg{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}}(\dv{{SortInt{{}}}}("5"), \top{{SortInt{{}}}}()))) [label{{}}("hidden"), non-executable{{}}()]
  axiom{{R}} \implies{{R}}(\and{{R}}(\not{{R}}(\bottom{{R}}()), \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, VarO:SortInt{{}}), \top{{R}}()))), \equals{{SortInt{{}}, R}}(Lblg{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}}(\dv{{SortInt{{}}}}("0"), \top{{SortInt{{}}}}()))) [label{{}}("otherwise"), owise{{}}()]
  axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(\ceil{{SortInt{{}}, SortS{{}}}}(Lblg{{}}(\dv{{SortInt{{}}}}("{argument}"))), Lblc{{}}()), \and{{SortS{{}}}}(\top{{SortS{{}}}}(), Lblb{{}}())) [label{{}}("guarded")]
endmodule []"#
    );
    BackendDefinition::internalize(&parse_definition(&text).expect("the text parses"), "M")
        .expect("the text loads")
}

/// The definedness of g(1) where the non-executable g(1) = 5 may apply beside the owise g(_) = 0.
///
/// A deferred atom `Defined(g(1))` (the operand an `#if` discards, which is never evaluated) is
/// decided only by bounded steps; the one equation step there selects the owise equation and
/// declines, so the atom stays open, in both modes: no reading is taken. Where the sibling cannot
/// apply (g(2)) the step decides the atom. A rule condition `\ceil(g(1))` is an ordinary
/// condition: its evaluation meets the owise equation in the scan, and a strict run stops at
/// equation-nonexecutable-beside-owise, while a default-mode run takes `in-order`, records it,
/// and keeps g(1) unevaluated, so the condition is undecided and the leaf indeterminate
/// ([`assert_reads_in_order`]); at g(2) the run steps to b in both modes, taking no reading.
#[test]
fn a_definedness_decision_over_the_owise_application_takes_no_reading() {
    let at_one = deferred_definition("1");
    let at_two = deferred_definition("2");
    let atom = |definition: &BackendDefinition, argument: &str| {
        Predicate::Defined(internal_term(
            definition,
            &format!(r#"Lblg{{}}(\dv{{SortInt{{}}}}("{argument}"))"#),
        ))
    };
    for mode in MODES {
        let _scope = ReadingScope::enter(mode);
        let open = atom(&at_one, "1");
        assert_eq!(
            simplify_predicate_with_solver(
                &at_one,
                &open,
                &[],
                SimplificationOptions::default(),
                &NoSolver
            )
            .expect("not stopped"),
            open,
            "{mode:?}"
        );
        assert_eq!(
            simplify_predicate_with_solver(
                &at_two,
                &atom(&at_two, "2"),
                &[],
                SimplificationOptions::default(),
                &NoSolver
            )
            .expect("not stopped"),
            Predicate::True,
            "{mode:?}"
        );
    }
    assert_eq!(
        run_from(&at_one, "Lblc{}()", ReadingMode::Strict)
            .into_iter()
            .map(|(term, point, _)| (term, point))
            .collect::<Vec<_>>(),
        [(
            printed(&at_one, "Lblc{}()"),
            Some(OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE)
        )],
        "strict"
    );
    assert_reads_in_order(&at_one, "Lblc{}()");
    for mode in MODES {
        assert_eq!(
            run_from(&at_two, "Lblc{}()", mode)
                .into_iter()
                .map(|(term, point, _)| (term, point))
                .collect::<Vec<_>>(),
            [(printed(&at_two, "Lblb{}()"), None)],
            "{mode:?}"
        );
    }
}

/// kk:t214-eq-nonexec-owise's shape: a non-executable f(a) = b beside the owise equation
/// f(_) = c, whose premise names no executable sibling (there is none). Where the
/// non-executable sibling may match (f(a), and f(V) with V a variable) the owise equation's
/// application stops at equation-nonexecutable-beside-owise in strict mode, and in default mode
/// takes `in-order`, recorded, and is kept unevaluated; where it cannot (f(b)) the owise equation
/// applies in both modes, taking no reading (the contrast).
fn beside_a_nonexecutable_sibling(start: &str) -> BackendDefinition {
    definition(
        1,
        start,
        &[
            equation(
                None,
                &["Lbla{}()"],
                "Lblb{}()",
                r#"label{}("hidden"), non-executable{}()"#,
            ),
            equation(
                Some(&negated_siblings(&[])),
                &["VarO:SortS{}"],
                "Lblc{}()",
                r#"label{}("otherwise"), owise{}()"#,
            ),
        ],
    )
}

#[test]
fn an_owise_equation_where_a_nonexecutable_sibling_may_match_stops() {
    let definition = beside_a_nonexecutable_sibling("Lblf{}(Lbla{}())");
    // No executable sibling: the premise `\not(\bottom)` is discharged, in the owise group.
    assert_eq!(
        reading(&definition, "otherwise"),
        Some(PremiseReading::Discharged {
            after_siblings: false
        })
    );
    // Work no run answers with (no reading scope) withholds the point: the application stays.
    let kept = simplify(
        &definition,
        &internal_term(&definition, "Lblf{}(Lbla{}())"),
        SimplificationOptions::default(),
    )
    .expect("a withheld point is no stop");
    assert_eq!(
        format!("{:?}", kept.term),
        printed(&definition, "Lblf{}(Lbla{}())")
    );
    assert!(kept.applied_rules.is_empty(), "{:?}", kept.applied_rules);
    for source in ["Lblf{}(Lbla{}())", "Lblf{}(VarV:SortS{})"] {
        assert_stops_strict_and_keeps_in_order(&definition, source);
    }
    assert_eq!(
        run(&definition, ReadingMode::Strict),
        [(
            printed(&definition, "Lbld{}()"),
            Some(OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE)
        )],
        "strict"
    );
    assert_reads_in_order(&definition, "Lbld{}()");
}

/// At `source`, an application an owise equation applies to where a non-executable sibling may
/// apply: a strict simplification stops at equation-nonexecutable-beside-owise; a default-mode
/// one takes `in-order`, records it, and keeps the application as written, applying no
/// equation.
fn assert_stops_strict_and_keeps_in_order(definition: &BackendDefinition, source: &str) {
    let point = OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE;
    match simplified(definition, source, ReadingMode::Strict) {
        Err(SimplificationError::OpenPoint { point: stopped, .. }) => {
            assert_eq!(stopped, point, "strict {source}");
        }
        other => panic!("strict {source}: {other:?}"),
    }
    let scope = ReadingScope::enter(ReadingMode::Default);
    let kept = simplify(
        definition,
        &internal_term(definition, source),
        SimplificationOptions::default(),
    )
    .unwrap_or_else(|error| panic!("default {source}: {error:?}"));
    assert_eq!(
        format!("{:?}", kept.term),
        printed(definition, source),
        "{source}"
    );
    assert!(kept.applied_rules.is_empty(), "{:?}", kept.applied_rules);
    assert_eq!(
        scope
            .readings()
            .iter()
            .map(|reading| point.parameter().reading_id(reading.reading))
            .collect::<Vec<_>>(),
        ["kk:t214-eq-nonexec-owise#in-order"],
        "default {source}"
    );
}

#[test]
fn an_owise_equation_where_no_nonexecutable_sibling_can_match_runs_on() {
    let definition = beside_a_nonexecutable_sibling("Lblf{}(Lbla{}())");
    let c = printed(&definition, "Lblc{}()");
    for mode in MODES {
        assert_eq!(
            simplified(&definition, "Lblf{}(Lblb{}())", mode).expect("not stopped"),
            (c.clone(), vec!["otherwise".to_owned()]),
            "{mode:?}"
        );
    }
    let definition = beside_a_nonexecutable_sibling("Lblf{}(Lblb{}())");
    for mode in MODES {
        assert_eq!(run(&definition, mode), [(c.clone(), None)], "{mode:?}");
    }
}

/// A non-executable sibling f(X) = b requires X = a, which matches every application, beside the
/// owise equation f(_) = c. At f(b) the sibling matches and its `requires` is false, so it cannot
/// apply, every reading agrees, and the owise equation applies in both modes. At f(a) its
/// `requires` holds and at f(V) it is undecided: the sibling may apply, and the application stops
/// at equation-nonexecutable-beside-owise in strict mode and takes `in-order` in default mode.
fn beside_a_conditional_nonexecutable_sibling(start: &str) -> BackendDefinition {
    let sibling = r#"axiom{R} \implies{R}(\and{R}(\equals{SortS{}, R}(VarX:SortS{}, Lbla{}()), \and{R}(\in{SortS{}, R}(X0:SortS{}, VarX:SortS{}), \top{R}())), \equals{SortS{}, R}(Lblf{}(X0:SortS{}), \and{SortS{}}(Lblb{}(), \top{SortS{}}()))) [label{}("hidden"), non-executable{}()]"#;
    definition(
        1,
        start,
        &[
            sibling.to_owned(),
            equation(
                Some(&negated_siblings(&[])),
                &["VarO:SortS{}"],
                "Lblc{}()",
                r#"label{}("otherwise"), owise{}()"#,
            ),
        ],
    )
}

#[test]
fn a_nonexecutable_sibling_whose_requires_is_false_does_not_stop_the_owise_equation() {
    let definition = beside_a_conditional_nonexecutable_sibling("Lblf{}(Lblb{}())");
    let c = printed(&definition, "Lblc{}()");
    for mode in MODES {
        assert_eq!(
            simplified(&definition, "Lblf{}(Lblb{}())", mode).expect("not stopped"),
            (c.clone(), vec!["otherwise".to_owned()]),
            "{mode:?}"
        );
        assert_eq!(run(&definition, mode), [(c.clone(), None)], "{mode:?}");
    }
    for source in ["Lblf{}(Lbla{}())", "Lblf{}(VarV:SortS{})"] {
        assert_stops_strict_and_keeps_in_order(&definition, source);
    }
    let at_a = beside_a_conditional_nonexecutable_sibling("Lblf{}(Lbla{}())");
    assert_eq!(
        run(&at_a, ReadingMode::Strict),
        [(
            printed(&at_a, "Lbld{}()"),
            Some(OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE)
        )],
        "strict"
    );
    assert_reads_in_order(&at_a, "Lbld{}()");
}
