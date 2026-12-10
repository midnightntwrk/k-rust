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
use k_rust_backend::open_point::{NamedReadings, OpenPoint, OpenPoints, ReadingMode, ReadingScope};
use k_rust_backend::rewrite::{ExecutionOptions, HaltReason, IndeterminateReason, Pattern};
use k_rust_backend::rule::{ClassifiedAxiom, Predicate, PremiseReading};
use k_rust_backend::simplify::{SimplificationError, SimplificationOptions};
use k_rust_backend::smt::NoSolver;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{
    internal_term,
    unstopped::{simplify, simplify_predicate_with_solver},
    with_constructor_axioms,
};

const MODES: [ReadingMode; 2] = [ReadingMode::Default, ReadingMode::Strict];

/// kk:t400-ctor-functional's `one-value`: every constant of these fixtures is a kompile-shaped
/// constructor, declared `constructor{}()` and `functional{}()` with its one-value sentence (form
/// F1) written. Where a sibling's match or `requires` decides at it, its at most one element
/// rests on t400's point (`constructor-term-value-count`, ruling a8 (1)) and, the constant being
/// `functional{}()`, on kk:t397's beside it, either sufficing (f67851f3d2: the pair
/// [`END_COUNT`]); naming `one-value` alone answers there.
const ONE_VALUE: (&str, &str) = ("constructor-term-value-count", "one-value");

/// kk:t397's `functional-axiom`, which a default-mode end records beside [`ONE_VALUE`] where the
/// count its path owes is of a `functional{}()` constructor.
const FUNCTIONAL_AXIOM: (&str, &str) = ("functional-attribute-meaning", "functional-axiom");

/// T400-END: a final leaf is an end, its state claimed reached, which rests on the count of each
/// constructor a step on its path wrote that its term still holds (here a constant the rule
/// d => .. writes, or the constant the rule writes as f's argument where f's value still holds
/// it). A default-mode run records the pair [`ONE_VALUE`] and [`FUNCTIONAL_AXIOM`] there; none
/// is a reading of the owise premise these tests are about. A value of f that the rule did not
/// write (f(a) = b, the end `b`) owes nothing: f's application has at most one value, which
/// bounds the term its equation gives (T400-BOUND, kk:t244 (5)), so such an end reads no count.
/// The cause is checked by contrast: where f's value still holds the constant the rule wrote as
/// its argument (f(a) = a in
/// [`an_owise_equation_beside_a_sibling_above_200_gives_the_siblings_value`], f(b) = b in
/// [`a_strict_run_stops_before_its_first_step_where_the_load_rests_on_as_integer`]), the end owes
/// the pair.
const END_COUNT: [(&str, &str); 2] = [ONE_VALUE, FUNCTIONAL_AXIOM];

/// The open points a run in `mode` naming nothing halts at on an end of [`END_COUNT`]: a strict
/// run stops there, its state the end, open at both points of the pair together, either reading
/// sufficing (kk:t397's and kk:t400's ends: open on both; re-pinned from the one point
/// `constructor-term-value-count` when the pair's stop became a set); a default-mode run
/// records the count and halts at none.
fn end_point(mode: ReadingMode) -> Option<OpenPoints> {
    (mode == ReadingMode::Strict)
        .then(|| {
            OpenPoints::of([
                OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
                OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
            ])
        })
        .flatten()
}

/// The readings a default-mode run records at an end of [`END_COUNT`] beside `readings`, the
/// leaf's own, in the order a leaf lists them (by parameter); none in a strict run, which stops
/// at the end before recording them.
fn with_end_count(
    mode: ReadingMode,
    readings: &[(&'static str, &'static str)],
) -> Vec<(&'static str, &'static str)> {
    let mut all = readings.to_vec();
    if mode != ReadingMode::Strict {
        all.extend(END_COUNT);
        all.sort_unstable();
    }
    all
}

/// What a scope in `mode` names so that deciding a sibling at a constant of these fixtures takes
/// [`ONE_VALUE`]: the reading in a strict scope (one reading of the pair suffices), nothing in a
/// default-mode one, which takes the pair as the registry's defaults.
fn one_value_named(mode: ReadingMode) -> NamedReadings {
    match mode {
        ReadingMode::Strict => NamedReadings::from_ids(&["kk:t400-ctor-functional#one-value"])
            .expect("the reading is named"),
        _ => NamedReadings::default(),
    }
}

/// A definition of module `M` at the one sort `SortS{}`: the constructor constants `Lbla` to
/// `Lbld`, `Lblone` and `Lbltwo`, each with its one-value sentence (form F1) as a kompiled text
/// writes it, with kompile's no-confusion and injectivity sentences (forms F2 and F3,
/// [`with_constructor_axioms`]), the function `Lblf` of `arity` arguments, the rewrite axiom
/// d => `start`, and `axioms`.
fn definition(arity: usize, start: &str, axioms: &[String]) -> BackendDefinition {
    let mut text = String::from("[]\nmodule M\n  sort SortS{} []\n");
    for constant in ["Lbla", "Lblb", "Lblc", "Lbld", "Lblone", "Lbltwo"] {
        text.push_str(&format!(
            "  symbol {constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
        ));
        text.push_str(&format!(
            "  axiom{{R}} \\exists{{R}}(Val:SortS{{}}, \\equals{{SortS{{}}, R}}(Val:SortS{{}}, {constant}{{}}())) []\n"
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
    BackendDefinition::internalize(
        &with_constructor_axioms(parse_definition(&text).expect("the text parses")),
        "M",
    )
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
    // Deciding a sibling's match or `requires` at the argument reads a constant of these
    // fixtures as at most one element ([`ONE_VALUE`]); the subject here is the owise premise, so
    // a strict scope names it.
    let _scope = ReadingScope::enter_named(mode, one_value_named(mode));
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
fn run(definition: &BackendDefinition, mode: ReadingMode) -> Vec<(String, Option<OpenPoints>)> {
    run_from(definition, "Lbld{}()", mode)
        .into_iter()
        .map(|(term, point, _)| (term, point))
        .collect()
}

/// The run from `source` in default mode at kk:t214-eq-nonexec-owise's point, where an owise
/// equation applies and a non-executable sibling applies (its premise holds): the run takes the
/// default `in-order`, so the owise equation states nothing, and the sibling, an equation of the
/// theory whose attribute states nothing there, gives the application its value. Every leaf holds
/// `value`, records the reading by its id, and stops at no open point. (The value is defined, so
/// no step takes a reading of kk:t03-applied-rule-blocks for it.)
///
/// `counted` says whether the leaf records [`END_COUNT`]'s pair, which no owise point reads. It
/// does where deciding that the sibling applies rests on a constant's count ([`ONE_VALUE`]):
/// where its `requires` holds at the constant it binds, the instance is used there, which reads
/// the count (the instance carries `X ∈ a`, and `a` is its one element only under `one-value`),
/// with `functional-axiom` at the `functional{}()` constant. It does too where the leaf is an
/// end holding a constant its rule wrote, which owes its count there (T400-END); an end that is
/// f's value the rule did not write owes nothing (T400-BOUND).
fn assert_takes_in_order_value(
    definition: &BackendDefinition,
    source: &str,
    value: &str,
    counted: bool,
) {
    let subject = Pattern {
        term: internal_term(definition, source),
        constraints: Vec::new(),
    };
    let result = k_rust_backend::rewrite::execute_with_solver(
        definition,
        subject,
        ExecutionOptions {
            max_depth: 2,
            reading_mode: ReadingMode::Default,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    );
    assert!(!result.leaves.is_empty(), "{source}");
    let mut ids = std::collections::BTreeSet::new();
    for leaf in &result.leaves {
        assert!(
            !matches!(
                &leaf.halt_reason,
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { .. })
                    | HaltReason::Simplification(SimplificationError::OpenPoint { .. })
            ),
            "{source}: {:?}",
            leaf.halt_reason
        );
        assert_eq!(
            format!("{:?}", leaf.pattern.term),
            printed(definition, value),
            "{source}"
        );
        for reading in leaf.readings() {
            let parameter = k_rust_backend::open_point::Parameter::named(reading.parameter)
                .expect("a registry parameter");
            ids.insert(parameter.reading_id(reading.reading));
        }
    }
    let mut expected = vec!["kk:t214-eq-nonexec-owise#in-order"];
    if counted {
        // The pair of [`END_COUNT`], read at the constant's `functional{}()` declaration.
        expected.push("kk:t397-functional-attribute-alone#functional-axiom");
        expected.push("kk:t400-ctor-functional#one-value");
    }
    assert_eq!(ids.into_iter().collect::<Vec<_>>(), expected, "{source}");
}

/// [`run`] from `source`, with each leaf's halt reason as it prints.
fn run_from(
    definition: &BackendDefinition,
    source: &str,
    mode: ReadingMode,
) -> Vec<(String, Option<OpenPoints>, String)> {
    run_from_naming(definition, source, mode, NamedReadings::default())
}

/// [`run_from`] naming `named` (`ExecutionOptions::named_readings`).
fn run_from_naming(
    definition: &BackendDefinition,
    source: &str,
    mode: ReadingMode,
    named: NamedReadings,
) -> Vec<(String, Option<OpenPoints>, String)> {
    let subject = Pattern {
        term: internal_term(definition, source),
        constraints: Vec::new(),
    };
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        subject,
        ExecutionOptions {
            max_depth: 2,
            reading_mode: mode,
            named_readings: named,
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
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. }) => {
                    Some(*points)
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
/// simplification and by a run from d. The run's end `a`, the constant d's rule wrote, owes its
/// count ([`end_point`]).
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
        assert_eq!(
            run(&definition, mode),
            [(a.clone(), end_point(mode))],
            "{mode:?}"
        );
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
/// A deferred atom `Defined(g(1))` (the operand an `#if` discards) is not decided by the bounded
/// steps: the one equation step there selects the owise equation and declines. Its subject is
/// ground, so it is evaluated (`simplify::ground_value_defined`), which meets the owise point as
/// a rule condition does: a default-mode scope takes `in-order`, records it, and the value `5`
/// establishes the atom; a strict scope takes no reading, so the atom stays open and nothing is
/// recorded. Where the sibling cannot apply (g(2)) the step decides the atom, taking no reading.
/// A rule condition `\ceil(g(1))` is an ordinary condition: its evaluation meets the owise
/// equation in the scan, and a strict run stops at equation-nonexecutable-beside-owise, while a
/// default-mode run takes `in-order`, records it, and evaluates g(1) by the sibling, so the
/// condition holds and the run steps to b
/// ([`assert_takes_in_order_value`]); at g(2) the run steps to b in both modes, taking no
/// reading of the owise point. Its end `b`, which the rule wrote, owes its count (T400-END): a
/// strict run stops there, its state `b`, open at the pair of [`END_COUNT`] ([`end_point`]; no
/// one-value sentence speaks of `b` in this text), unlike the stop at `c` above, which is the
/// owise point's, before the step. So the default-mode leaf at g(1) records that pair beside
/// `in-order`, and it is the end's, not the definedness decision's (a decision about
/// `\ceil(g(1))` over `Int` reads no constructor's count): a strict run naming `in-order` steps
/// past `c` and stops at the end `b` on the pair alone.
#[test]
fn a_deferred_decision_over_the_owise_application_takes_the_reading_its_evaluation_rests_on() {
    let at_one = deferred_definition("1");
    let at_two = deferred_definition("2");
    let atom = |definition: &BackendDefinition, argument: &str| {
        Predicate::Defined(internal_term(
            definition,
            &format!(r#"Lblg{{}}(\dv{{SortInt{{}}}}("{argument}"))"#),
        ))
    };
    for mode in MODES {
        let scope = ReadingScope::enter(mode);
        let open = atom(&at_one, "1");
        let decided = simplify_predicate_with_solver(
            &at_one,
            &open,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("not stopped");
        let readings = scope
            .readings()
            .iter()
            .map(|reading| (reading.parameter, reading.reading))
            .collect::<Vec<_>>();
        if mode == ReadingMode::Default {
            assert_eq!(decided, Predicate::True, "{mode:?}");
            assert_eq!(
                readings,
                [("equation-nonexecutable-beside-owise", "in-order")],
                "{mode:?}"
            );
        } else {
            assert_eq!(decided, open, "{mode:?}");
            assert_eq!(readings, [], "{mode:?}");
        }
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
            Some(OpenPoints::from(
                OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE
            ))
        )],
        "strict"
    );
    assert_takes_in_order_value(&at_one, "Lblc{}()", "Lblb{}()", true);
    assert_eq!(
        run_from_naming(
            &at_one,
            "Lblc{}()",
            ReadingMode::Strict,
            NamedReadings::from_ids(&["kk:t214-eq-nonexec-owise#in-order"])
                .expect("in-order is a reading krust takes")
        )
        .into_iter()
        .map(|(term, point, _)| (term, point))
        .collect::<Vec<_>>(),
        [(printed(&at_one, "Lblb{}()"), end_point(ReadingMode::Strict))],
        "strict naming in-order"
    );
    for mode in MODES {
        assert_eq!(
            run_from(&at_two, "Lblc{}()", mode)
                .into_iter()
                .map(|(term, point, _)| (term, point))
                .collect::<Vec<_>>(),
            [(printed(&at_two, "Lblb{}()"), end_point(mode))],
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
    assert_stops_strict_and_keeps_in_order(&definition, "Lblf{}(Lbla{}())", Some("Lblb{}()"));
    assert_stops_strict_and_keeps_in_order(&definition, "Lblf{}(VarV:SortS{})", None);
    assert_eq!(
        run(&definition, ReadingMode::Strict),
        [(
            printed(&definition, "Lbld{}()"),
            Some(OpenPoints::from(
                OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE
            ))
        )],
        "strict"
    );
    assert_takes_in_order_value(&definition, "Lbld{}()", "Lblb{}()", false);
}

/// At `source`, an application an owise equation applies to where a non-executable sibling may
/// apply: a strict simplification stops at equation-nonexecutable-beside-owise; a default-mode
/// one takes `in-order` and records it. Where the sibling applies (`value` given) the application
/// is the sibling's value, by the sibling alone; where it only may, the application is kept as
/// written, applying no equation.
fn assert_stops_strict_and_keeps_in_order(
    definition: &BackendDefinition,
    source: &str,
    value: Option<&str>,
) {
    let point = OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE;
    match simplified(definition, source, ReadingMode::Strict) {
        Err(SimplificationError::OpenPoint {
            points: stopped, ..
        }) => {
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
        printed(definition, value.unwrap_or(source)),
        "{source}"
    );
    let expected: &[&str] = if value.is_some() { &["hidden"] } else { &[] };
    assert_eq!(kept.applied_rules.to_vec(), expected, "{source}");
    // Beside it, the sibling's match at a constant argument may read [`ONE_VALUE`], with
    // [`FUNCTIONAL_AXIOM`] at these `functional{}()` constants (the pair of [`END_COUNT`]); the
    // subject here is the owise point's reading.
    assert_eq!(
        scope
            .readings()
            .iter()
            .filter(|reading| !END_COUNT.contains(&(reading.parameter, reading.reading)))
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
    // The run's end `c`, which f's owise equation gives for the rule's f(b), is f's value the
    // rule did not write and owes nothing ([`END_COUNT`], T400-BOUND); the owise point is not met.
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
        // The end `c` is f's value the rule did not write and owes nothing (T400-BOUND); the
        // owise point is not met.
        assert_eq!(run(&definition, mode), [(c.clone(), None)], "{mode:?}");
    }
    assert_stops_strict_and_keeps_in_order(&definition, "Lblf{}(Lbla{}())", Some("Lblb{}()"));
    assert_stops_strict_and_keeps_in_order(&definition, "Lblf{}(VarV:SortS{})", None);
    let at_a = beside_a_conditional_nonexecutable_sibling("Lblf{}(Lbla{}())");
    // Deciding the sibling's `requires` X = a at `a` reads `a`'s at most one element, which
    // either reading of the pair of [`END_COUNT`] gives at the `functional{}()` constant `a`
    // (f67851f3d2: a constructor declared `functional{}()` asks the pair): a strict run naming
    // nothing stops there first, open at both points ([`end_point`]'s set, STOPSET), and one
    // naming `one-value` stops at the owise point.
    assert_eq!(
        run(&at_a, ReadingMode::Strict),
        [(printed(&at_a, "Lbld{}()"), end_point(ReadingMode::Strict))],
        "strict"
    );
    assert_eq!(
        run_from_naming(
            &at_a,
            "Lbld{}()",
            ReadingMode::Strict,
            one_value_named(ReadingMode::Strict)
        )
        .into_iter()
        .map(|(term, point, _)| (term, point))
        .collect::<Vec<_>>(),
        [(
            printed(&at_a, "Lbld{}()"),
            Some(OpenPoints::from(
                OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE
            ))
        )],
        "strict naming one-value"
    );
    // In default mode the sibling's `requires` a = a holds at `a`, so its instance at X ∈ a is
    // used, which reads `a`'s count, and the sibling gives the application its value.
    assert_takes_in_order_value(&at_a, "Lbld{}()", "Lblb{}()", true);
}

/// [`beside_a_conditional_nonexecutable_sibling`] with the sibling's `requires` negated:
/// f(X) = b requires `\not(X = a)`.
fn beside_a_negated_nonexecutable_sibling(start: &str) -> BackendDefinition {
    let sibling = r#"axiom{R} \implies{R}(\and{R}(\not{R}(\equals{SortS{}, R}(VarX:SortS{}, Lbla{}())), \and{R}(\in{SortS{}, R}(X0:SortS{}, VarX:SortS{}), \top{R}())), \equals{SortS{}, R}(Lblf{}(X0:SortS{}), \and{SortS{}}(Lblb{}(), \top{SortS{}}()))) [label{}("hidden"), non-executable{}()]"#;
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

/// The cause of the refutation at f(b) above taking no reading: X = a stands positively in the
/// sibling's `requires`, and `b`'s apartness from `a` carries to every element of `b`, so the
/// instance at X ∈ b is refuted whatever `b` counts. Negated, the sibling's `requires` at f(a) is
/// refuted where `a` is one element, but under kk:t400-ctor-functional's `at-least-one` an
/// element x of `a` need not equal `a` (`\equals(x, a)` states that `a` is x alone), so there the
/// instance may apply: the refutation rests on `a`'s count, which either reading of the pair of
/// [`END_COUNT`] gives at the `functional{}()` constant `a` (f67851f3d2). A strict run naming
/// nothing stops at it, at d, before the step, open at both points (where the refutation at f(b)
/// above lets its strict run step and end at `c`, which owes nothing); one naming `one-value`,
/// and a default-mode run, refute the sibling and apply the owise equation. The default-mode end
/// records the pair the refutation read; the end `c` itself, f's value the rule did not write,
/// owes nothing (T400-BOUND).
#[test]
fn a_refutation_at_a_negative_position_rests_on_the_count() {
    let at_a = beside_a_negated_nonexecutable_sibling("Lblf{}(Lbla{}())");
    let c = printed(&at_a, "Lblc{}()");
    assert_eq!(
        run(&at_a, ReadingMode::Strict),
        [(printed(&at_a, "Lbld{}()"), end_point(ReadingMode::Strict))],
        "strict"
    );
    assert_eq!(
        run_from_naming(
            &at_a,
            "Lbld{}()",
            ReadingMode::Strict,
            one_value_named(ReadingMode::Strict)
        )
        .into_iter()
        .map(|(term, point, _)| (term, point))
        .collect::<Vec<_>>(),
        [(c.clone(), None)],
        "strict naming one-value"
    );
    assert_eq!(
        run_with_readings(&at_a, ReadingMode::Default),
        [(c, END_COUNT.to_vec(), None)],
        "default"
    );
}

/// The run from d in `mode`, two steps deep: each leaf's term as the internal term prints, its
/// readings as (parameter, reading), and the open point it halted at, if it did.
#[allow(clippy::type_complexity)]
fn run_with_readings(
    definition: &BackendDefinition,
    mode: ReadingMode,
) -> Vec<(
    String,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
)> {
    run_with_readings_under(definition, mode, NamedReadings::default())
}

/// [`run_with_readings`] under the named readings `named` (`ExecutionOptions::named_readings`).
#[allow(clippy::type_complexity)]
fn run_with_readings_under(
    definition: &BackendDefinition,
    mode: ReadingMode,
    named: NamedReadings,
) -> Vec<(
    String,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
)> {
    let subject = Pattern {
        term: internal_term(definition, "Lbld{}()"),
        constraints: Vec::new(),
    };
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        subject,
        ExecutionOptions {
            max_depth: 2,
            reading_mode: mode,
            named_readings: named,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves
    .iter()
    .map(|leaf| {
        (
            format!("{:?}", leaf.pattern.term),
            leaf.readings()
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect(),
            match &leaf.halt_reason {
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. }) => {
                    Some(*points)
                }
                HaltReason::Simplification(SimplificationError::OpenPoint { points, .. }) => {
                    Some(*points)
                }
                _ => None,
            },
        )
    })
    .collect()
}

/// kk:t425-eq-owise-beside-another-priority's text: f(X0) = b where X0 is a, marked `owise`
/// beside `first`, and f(X0) = c where X0 is `second_at`, marked `second`; d => f(a).
fn owise_beside(first: &str, second_at: &str, second: &str) -> BackendDefinition {
    definition(
        1,
        "Lblf{}(Lbla{}())",
        &[
            equation(
                None,
                &["Lbla{}()"],
                "Lblb{}()",
                &format!(r#"label{{}}("e1"), owise{{}}(), {first}"#),
            ),
            equation(
                None,
                &[second_at],
                "Lblc{}()",
                &format!(r#"label{{}}("e2"), {second}"#),
            ),
        ],
    )
}

const ATTRIBUTE: (&str, &str) = ("equation-owise-beside-priority", "priority-attribute");
const OWISE: (&str, &str) = ("equation-owise-beside-priority", "priority-owise");

/// equation-owise-beside-priority, policy least-candidate: an equation marked owise beside one
/// number N ranks at min(N, 200). Where it and an equation whose number lies in
/// [min(N, 200), max(N, 200)] both apply, a default-mode run takes the pick and records it, and
/// a strict run stops there. c37's text (N = 40 beside 50): 40, `priority-attribute`, e1
/// restricts e2 and d steps to b; c122's text (N = 300 beside 250): 200, `priority-owise`, e1
/// restricts e2 again, and d steps to b. The end `b` is f's value the rule did not write, so it
/// owes no count (T400-BOUND): the pick is the leaf's one reading.
#[test]
fn an_owise_equation_beside_another_number_takes_the_least_candidate_where_it_bears() {
    for (first, second, reading) in [
        (r#"priority{}("40")"#, r#"priority{}("50")"#, ATTRIBUTE),
        (r#"priority{}("300")"#, r#"priority{}("250")"#, OWISE),
    ] {
        let definition = owise_beside(first, "Lbla{}()", second);
        let b = printed(&definition, "Lblb{}()");
        assert_eq!(
            run_with_readings(&definition, ReadingMode::Default),
            [(b, vec![reading], None)],
            "{first} beside {second}"
        );
        let strict = run_with_readings(&definition, ReadingMode::Strict);
        assert_eq!(strict.len(), 1, "{strict:?}");
        assert_eq!(
            (&strict[0].1, strict[0].2),
            (
                &vec![],
                Some(OpenPoints::from(OpenPoint::EQUATION_OWISE_BESIDE_PRIORITY))
            ),
            "{first} beside {second}"
        );
        assert_eq!(
            simplified(&definition, "Lblf{}(Lbla{}())", ReadingMode::Strict),
            Err(SimplificationError::OpenPoint {
                points: OpenPoint::EQUATION_OWISE_BESIDE_PRIORITY.into(),
                term: internal_term(&definition, "Lblf{}(Lbla{}())"),
            })
        );
    }
}

/// Where the readings give one value the run takes none, in either mode: owise beside 200 states
/// one number, of no form (before a sibling of 250); a sibling below both candidates (30) comes
/// first under either; a sibling above both (250 beside 40) comes after under either; and a
/// sibling whose number lies between them but which does not apply at the argument (e2 at b,
/// f(a) its subject) leaves e1 alone. Each end is f's value the rule did not write, so it owes
/// no count either (T400-BOUND): the leaf reads nothing and halts at no point.
#[test]
fn an_owise_equation_beside_another_number_reads_nothing_where_the_readings_agree() {
    for (first, second_at, second, end) in [
        (
            r#"priority{}("200")"#,
            "Lbla{}()",
            r#"priority{}("250")"#,
            "Lblb{}()",
        ),
        (
            r#"priority{}("40")"#,
            "Lbla{}()",
            r#"priority{}("30")"#,
            "Lblc{}()",
        ),
        (
            r#"priority{}("40")"#,
            "Lbla{}()",
            r#"priority{}("250")"#,
            "Lblb{}()",
        ),
        (
            r#"priority{}("40")"#,
            "Lblb{}()",
            r#"priority{}("50")"#,
            "Lblb{}()",
        ),
    ] {
        let definition = owise_beside(first, second_at, second);
        let end = printed(&definition, end);
        for mode in MODES {
            assert_eq!(
                run_with_readings(&definition, mode),
                [(end.clone(), vec![], None)],
                "{first} beside {second} at {second_at}, {mode:?}"
            );
        }
    }
}

/// f(X0) = b where X0 is a, marked `first`, and f(X0) = c where X0 is `second_at`, marked
/// `second`; d => f(a).
fn two_equations(first: &str, second_at: &str, second: &str) -> BackendDefinition {
    definition(
        1,
        "Lblf{}(Lbla{}())",
        &[
            equation(
                None,
                &["Lbla{}()"],
                "Lblb{}()",
                &format!(r#"label{{}}("e1"), {first}"#),
            ),
            equation(
                None,
                &[second_at],
                "Lblc{}()",
                &format!(r#"label{{}}("e2"), {second}"#),
            ),
        ],
    )
}

const AS_INTEGER: (&str, &str) = ("priority-not-a-numeral", "as-integer");
const FIFTY: &str = r#"priority{}("50")"#;

/// priority-not-a-numeral, policy nonnegative-numeral-else-unstated: e1's `"+5"` is 5 by the
/// pick `as-integer`, and any natural under `unstated`, so where e1 and e2 (of 50)
/// both apply at f(a), its value rests on the pick: a default-mode run takes e1 (5 before 50),
/// d steps to b and the leaf records `as-integer`; a strict run stops there, naming the point.
/// Where e2 does not apply at f(a) (e2 at b), no step's order rests on the pick, but the load's
/// verdicts may (an equation of f so read beside another, `definition::load_readings`, a coarse
/// record): a default-mode run's leaf lists the reading, and a strict run stops at d before its
/// first step (`open_point::unread_load_verdict_reading`). Moved: the strict run stepped to b
/// with no reading while the load's verdicts rested on the pick unasked (ruling a8). The end `b`
/// is f's value the rule did not write and owes no count (T400-BOUND).
#[test]
fn a_plus_signed_equation_priority_whose_order_bears_stops_strict_and_records_as_integer() {
    let definition = two_equations(r#"priority{}("+5")"#, "Lbla{}()", FIFTY);
    let b = printed(&definition, "Lblb{}()");
    assert_eq!(
        run_with_readings(&definition, ReadingMode::Default),
        [(b.clone(), vec![AS_INTEGER], None)]
    );
    let strict = run_with_readings(&definition, ReadingMode::Strict);
    assert_eq!(strict.len(), 1, "{strict:?}");
    assert_eq!(
        (&strict[0].1, strict[0].2),
        (
            &vec![],
            Some(OpenPoints::from(OpenPoint::PRIORITY_NOT_A_NUMERAL))
        )
    );
    assert_eq!(
        simplified(&definition, "Lblf{}(Lbla{}())", ReadingMode::Strict),
        Err(SimplificationError::OpenPoint {
            points: OpenPoint::PRIORITY_NOT_A_NUMERAL.into(),
            term: internal_term(&definition, "Lblf{}(Lbla{}())"),
        })
    );
    let apart = two_equations(r#"priority{}("+5")"#, "Lblb{}()", FIFTY);
    let b = printed(&apart, "Lblb{}()");
    assert_eq!(
        run_with_readings(&apart, ReadingMode::Strict),
        [(
            printed(&apart, "Lbld{}()"),
            vec![],
            Some(OpenPoints::from(OpenPoint::PRIORITY_NOT_A_NUMERAL))
        )]
    );
    assert_eq!(
        run_with_readings(&apart, ReadingMode::Default),
        [(b, vec![AS_INTEGER], None)]
    );
}

/// The texts above under the named reading `kk:t409-priority-not-numeral#as-integer`: a strict
/// run takes the load's record of the pick as named and steps as the default-mode run does,
/// listing the reading, both where the equations' order at f(a) rests on it
/// (`rule_order::equation_pair_readings`) and where only the load's verdicts do (e2 at b,
/// `open_point::unread_load_verdict_reading`). It ends at `b`, not at d, listing the pick: the
/// end is f's value the rule did not write and owes no count (T400-BOUND), so the strict run
/// does not stop there either.
#[test]
fn a_strict_run_naming_as_integer_steps_on_the_equation_order_and_the_load_verdicts() {
    let named = NamedReadings::from_ids(&["kk:t409-priority-not-numeral#as-integer"])
        .expect("as-integer is a reading krust takes");
    for second_at in ["Lbla{}()", "Lblb{}()"] {
        let definition = two_equations(r#"priority{}("+5")"#, second_at, FIFTY);
        assert_eq!(
            run_with_readings_under(&definition, ReadingMode::Strict, named.clone()),
            [(printed(&definition, "Lblb{}()"), vec![AS_INTEGER], None)],
            "e2 at {second_at}"
        );
    }
}

/// An `owise` equation whose kompile premise negates its one sibling, of `"+5"`: the load
/// discharges the premise by the order, the sibling (5 by priority-not-a-numeral's pick
/// `as-integer`) before the owise 200, and under `unstated` the sibling's number is any natural,
/// so that verdict rests on the pick, which no step asks (at f(b) the sibling does not apply, so
/// no two equations both apply). The load records `as-integer` (coarse), so a default-mode run
/// steps d to f(b) = b by the owise equation and its leaf lists it; a strict run stops at d
/// before its first step, naming the point and taking no reading. Contrast: with the digits
/// `"5"` the strict run steps to b, where it stops at the end's own count ([`end_point`]). A
/// default-mode end records that count beside the pick ([`END_COUNT`]).
#[test]
fn a_strict_run_stops_before_its_first_step_where_the_load_rests_on_as_integer() {
    let with = |sibling: &str| {
        definition(
            1,
            "Lblf{}(Lblb{}())",
            &[
                equation(
                    None,
                    &["Lbla{}()"],
                    "Lblc{}()",
                    &format!(r#"label{{}}("sibling"), priority{{}}("{sibling}")"#),
                ),
                equation(
                    Some(&negated_siblings(&[("", "Lbla{}()")])),
                    &["VarO:SortS{}"],
                    "Lblb{}()",
                    r#"label{}("otherwise"), owise{}()"#,
                ),
            ],
        )
    };
    let signed = with("+5");
    assert!(
        matches!(
            reading(&signed, "otherwise"),
            Some(PremiseReading::Discharged { .. })
        ),
        "{:?}",
        reading(&signed, "otherwise")
    );
    let b = printed(&signed, "Lblb{}()");
    assert_eq!(
        run_with_readings(&signed, ReadingMode::Default),
        [(
            b.clone(),
            with_end_count(ReadingMode::Default, &[AS_INTEGER]),
            None
        )]
    );
    assert_eq!(
        run_with_readings(&signed, ReadingMode::Strict),
        [(
            printed(&signed, "Lbld{}()"),
            vec![],
            Some(OpenPoints::from(OpenPoint::PRIORITY_NOT_A_NUMERAL))
        )]
    );
    let digits = with("5");
    assert_eq!(
        run_with_readings(&digits, ReadingMode::Strict),
        [(
            printed(&digits, "Lblb{}()"),
            vec![],
            end_point(ReadingMode::Strict)
        )]
    );
}

/// c59's shape: the owise equation of 40 has kompile's premise, which negates its sibling of 50,
/// so the load discharges it by trying the equation after every sibling group, and the two never
/// both apply: f(a) = c by the sibling, f(b) = b by the owise equation, in both modes and with no
/// reading. Beside another `owise` equation of 200, which the premise does not name and which
/// the equation of 40 restricts, the premise is evaluated as written instead, at 40.
#[test]
fn an_owise_equation_beside_another_number_keeps_its_premise() {
    let equations = |extra: Option<String>| {
        let mut axioms = vec![
            equation(None, &["Lbla{}()"], "Lblc{}()", r#"label{}("sibling")"#),
            equation(
                Some(&negated_siblings(&[("", "Lbla{}()")])),
                &["VarO:SortS{}"],
                "Lblb{}()",
                r#"label{}("otherwise"), owise{}(), priority{}("40")"#,
            ),
        ];
        axioms.extend(extra);
        definition(1, "Lblf{}(Lbla{}())", &axioms)
    };
    let definition = equations(None);
    assert_eq!(
        reading(&definition, "otherwise"),
        Some(PremiseReading::Discharged {
            after_siblings: true
        })
    );
    for mode in MODES {
        let scope = ReadingScope::enter(mode);
        for (argument, value, rule) in [("Lbla", "Lblc", "sibling"), ("Lblb", "Lblb", "otherwise")]
        {
            assert_eq!(
                simplify(
                    &definition,
                    &internal_term(&definition, &format!("Lblf{{}}({argument}{{}}())")),
                    SimplificationOptions::default(),
                )
                .map(|result| (format!("{:?}", result.term), result.applied_rules.to_vec())),
                Ok((
                    printed(&definition, &format!("{value}{{}}()")),
                    vec![rule.to_owned()]
                )),
                "{argument}, {mode:?}"
            );
        }
        assert_eq!(scope.readings(), [], "{mode:?}");
        drop(scope);
        // The run's end `c` is f's value the rule did not write and owes no count (T400-BOUND).
        assert_eq!(
            run_with_readings(&definition, mode),
            [(printed(&definition, "Lblc{}()"), vec![], None)],
            "{mode:?}"
        );
    }
    let beside_owise = equations(Some(equation(
        None,
        &["VarP:SortS{}"],
        "Lbla{}()",
        r#"label{}("second-owise"), owise{}()"#,
    )));
    assert_eq!(
        reading(&beside_owise, "otherwise"),
        Some(PremiseReading::Evaluated)
    );
}

/// KRS's catalogue case c59-eq-owise-prio40 (kompile's text of an equation marked owise beside
/// priority 40, its premise negating the sibling of 50): its definition loads, and f(5) = 5 and
/// f(-5) = 0 in both modes with no reading, the end its entry states under every reading.
#[test]
fn the_catalogue_case_of_owise_beside_priority_40_loads_and_takes_no_reading() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../krs/semantics/kore/cases/c59-eq-owise-prio40/definition.kompile-7.1.337-haskell.kore",
    );
    let text = std::fs::read_to_string(&path).expect("the case's definition is readable");
    let definition =
        BackendDefinition::internalize(&parse_definition(&text).expect("the text parses"), "CASE")
            .expect("the definition loads");
    let f = "Lblf'LParUndsRParUnds'CASE-SYNTAX'Unds'Int'Unds'Int";
    for mode in MODES {
        let scope = ReadingScope::enter(mode);
        for (argument, value) in [("5", "5"), ("-5", "0")] {
            let result = simplify(
                &definition,
                &internal_term(
                    &definition,
                    &format!(r#"{f}{{}}(\dv{{SortInt{{}}}}("{argument}"))"#),
                ),
                SimplificationOptions::default(),
            )
            .unwrap_or_else(|error| panic!("f({argument}), {mode:?}: {error:?}"));
            assert_eq!(
                result.term,
                internal_term(&definition, &format!(r#"\dv{{SortInt{{}}}}("{value}")"#)),
                "f({argument}), {mode:?}"
            );
        }
        assert_eq!(scope.readings(), [], "{mode:?}");
    }
}
