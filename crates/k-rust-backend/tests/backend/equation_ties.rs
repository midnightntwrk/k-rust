//! Two function equations of one priority group that both apply at one application and state
//! values that share no element, one of which has an element: the application has no allowed
//! denotation, and the text no model (kk:t836-written-facts-no-denotation [ruling], clause (a);
//! for `owise` equations alone, kk:t210-eq-several-owise [ruling]). The scan records the tie as a
//! contradicted claim (`path_facts::ContradictedTie`) instead of taking the first equation's
//! value silently. Each case that records none is the contrast of one that does, differing only
//! in the cause named.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::open_point::{OpenPoint, OpenPoints, ReadingMode};
use k_rust_backend::rewrite::Pattern;
use k_rust_backend::rewrite::{ExecutionOptions, ExecutionResult, HaltReason, IndeterminateReason};
use k_rust_backend::simplify::SimplificationError;
use k_rust_backend::term::Term;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

const MODES: [ReadingMode; 2] = [ReadingMode::Default, ReadingMode::Strict];

/// The constants a, b, c and d, each with `constructor{}()` and a written one-value sentence, and
/// f, a function; `apart` adds the written sentences that no two constants share an element.
/// The run is `d => f(a)`.
fn text(apart: bool, equations: &str) -> BackendDefinition {
    let constants = ["a", "b", "c", "d"];
    let mut source = String::from("[]\nmodule M\n  sort SortS{} []\n");
    for constant in constants {
        source.push_str(&format!(
            "  symbol Lbl{constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
        ));
    }
    source.push_str("  symbol Lblf{}(SortS{}) : SortS{} [function{}()]\n");
    for constant in constants {
        source.push_str(&format!(
            "  axiom{{R}} \\exists{{R}} (Val:SortS{{}}, \\equals{{SortS{{}}, R}} (Val:SortS{{}}, \
             Lbl{constant}{{}}())) [functional{{}}()]\n"
        ));
    }
    if apart {
        for (index, left) in constants.iter().enumerate() {
            for right in &constants[index + 1..] {
                source.push_str(&format!(
                    "  axiom{{}} \\not{{SortS{{}}}} (\\and{{SortS{{}}}} (Lbl{left}{{}}(), \
                     Lbl{right}{{}}())) [constructor{{}}()]\n"
                ));
            }
        }
    }
    source.push_str(equations);
    source
        .push_str("  axiom{} \\rewrites{SortS{}} (Lbld{}(), Lblf{}(Lbla{}())) []\nendmodule []\n");
    load(&source)
}

fn load(source: &str) -> BackendDefinition {
    let syntax = parse_definition(source).expect("the text parses");
    BackendDefinition::internalize(&syntax, "M").expect("the text loads")
}

/// `f(X0) = rhs` where X0 is in `premise`'s set, with the attributes `attributes`.
fn equation(premise: &str, rhs: &str, attributes: &str) -> String {
    format!(
        "  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\top{{R}} (), \\and{{R}} (\\in{{SortS{{}}, R}} \
         (X0:SortS{{}}, Lbl{premise}{{}}()), \\top{{R}} ())), \\equals{{SortS{{}}, R}} \
         (Lblf{{}}(X0:SortS{{}}), \\and{{SortS{{}}}} ({rhs}, \\top{{SortS{{}}}} ()))) \
         [{attributes}]\n"
    )
}

fn run(definition: &BackendDefinition, mode: ReadingMode) -> ExecutionResult {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, "Lbld{}()"),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
}

/// The ties the run recorded: the application, the two values, whether the group is of `owise`
/// equations alone, and whether the record is ground. A claim of another kind fails the test.
fn ties(result: &ExecutionResult) -> Vec<(Term, [Term; 2], bool, bool)> {
    result
        .contradicted_claims
        .iter()
        .map(|claim| {
            let tie = claim
                .equation_tie()
                .unwrap_or_else(|| panic!("a claim of another kind: {claim:#?}"));
            (
                tie.application.clone(),
                tie.values.clone(),
                tie.owise,
                claim.ground,
            )
        })
        .collect()
}

fn the_tie(definition: &BackendDefinition, owise: bool) -> Vec<(Term, [Term; 2], bool, bool)> {
    vec![(
        internal_term(definition, "Lblf{}(Lbla{}())"),
        [
            internal_term(definition, "Lblb{}()"),
            internal_term(definition, "Lblc{}()"),
        ],
        owise,
        true,
    )]
}

/// The readings the run's leaves recorded, each `parameter#reading`.
fn readings(result: &ExecutionResult) -> Vec<String> {
    let mut readings = result
        .leaves
        .iter()
        .flat_map(|leaf| leaf.readings())
        .map(|reading| format!("{}#{}", reading.parameter, reading.reading))
        .collect::<Vec<_>>();
    readings.sort();
    readings.dedup();
    readings
}

/// Two unmarked equations (one number, 50) both apply at a and state b and c, which written
/// sentences make apart: a ground tie in either mode, named as t836's (not `owise`), taking no
/// reading. Contrast: the same two equations with one value, b, record nothing: equal values
/// are one set.
#[test]
fn an_unmarked_tie_of_written_apart_values_is_recorded() {
    let tie = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation("a", "Lblc{}()", "")),
    );
    let agree = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation("a", "Lblb{}()", "")),
    );
    for mode in MODES {
        let result = run(&tie, mode);
        assert_eq!(ties(&result), the_tie(&tie, false), "{mode:?}");
        assert_eq!(readings(&result), Vec::<String>::new(), "{mode:?}");
        assert_eq!(ties(&run(&agree, mode)), [], "{mode:?}");
    }
}

/// Two `owise` equations, alone at their number, both apply at a with apart values: the tie is
/// one of `owise` equations alone (kk:t210-eq-several-owise). Contrast: an unmarked sibling
/// beside the first `owise` equation is of another group (50 against 200) and is tried first,
/// so f(a) is its value and no tie is recorded.
#[test]
fn an_owise_tie_is_recorded_as_one_of_owise_equations() {
    let tie = text(
        true,
        &(equation("a", "Lblb{}()", "owise{}()") + &equation("a", "Lblc{}()", "owise{}()")),
    );
    let other_group = text(
        true,
        &(equation("a", "Lblb{}()", "owise{}()") + &equation("a", "Lblc{}()", "")),
    );
    for mode in MODES {
        assert_eq!(ties(&run(&tie, mode)), the_tie(&tie, true), "{mode:?}");
        let result = run(&other_group, mode);
        assert_eq!(ties(&result), [], "{mode:?}");
        assert_eq!(
            result
                .leaves
                .iter()
                .map(|leaf| leaf.pattern.term.clone())
                .collect::<Vec<_>>(),
            [internal_term(&other_group, "Lblc{}()")],
            "{mode:?}"
        );
    }
}

/// A sibling whose premise does not hold at the argument (X0 in d, at a) does not apply, and
/// states nothing there: no tie. Contrast: the same sibling with its premise at a is the tie of
/// `an_unmarked_tie_of_written_apart_values_is_recorded`. A sibling of a smaller number
/// (priority 40) restricts the other, so only it applies: no tie either.
#[test]
fn a_sibling_that_does_not_apply_or_ranks_first_records_no_tie() {
    let not_applying = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation("d", "Lblc{}()", "")),
    );
    let ranked = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation("a", "Lblc{}()", "priority{}(\"40\")")),
    );
    for mode in MODES {
        assert_eq!(ties(&run(&not_applying, mode)), [], "{mode:?}");
        assert_eq!(ties(&run(&ranked, mode)), [], "{mode:?}");
    }
}

/// The leaves' terms, and the open point each halted at.
fn halts(result: &ExecutionResult) -> Vec<(Term, Option<OpenPoints>)> {
    result
        .leaves
        .iter()
        .map(|leaf| {
            (
                leaf.pattern.term.clone(),
                match &leaf.halt_reason {
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                        points, ..
                    })
                    | HaltReason::Simplification(SimplificationError::OpenPoint {
                        points, ..
                    }) => Some(*points),
                    _ => None,
                },
            )
        })
        .collect()
}

/// f(a) = g(c) and f(a) = b, one group, where g is a constructor of S and h one of T, a subsort
/// of S. Where g heads a written equation, the overload axiom g(inj(X)) = inj(h(X)) (no claim;
/// the load accepts an equation at a constructor that is no simplification only as an algebraic
/// or overload axiom, `verify::verify_function_head`, and refuses a constructor an algebraic one
/// identifies), kk:t396-ctor-attribute-alone's readings part: its default
/// `constructors-unless-equated` states nothing of g's terms against b, so g(c) = b has a model
/// and the first value stands, while its other readings state g's no confusion with b and the
/// tie no model. A default-mode run takes the default, records it and ends at g(c) with no tie;
/// a strict run stops at the point, recording neither. Contrast: the same text without the
/// overload axiom, where g is a free constructor apart from b under every reading: the tie is
/// recorded in both modes and no reading is taken. And the equated text with no tie (both
/// equations state g(c)): no stop and no reading.
#[test]
fn a_tie_against_an_equated_constructor_rests_on_the_constructor_attribute_meaning() {
    let g = "  sort SortT{} []\n  \
             symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]\n  \
             axiom{R} \\exists{R} (Val:SortS{}, \\equals{SortS{}, R} (Val:SortS{}, \
             inj{SortT{}, SortS{}}(From:SortT{}))) [subsort{SortT{}, SortS{}}()]\n  \
             symbol Lblg{}(SortS{}) : SortS{} [constructor{}()]\n  \
             symbol Lblh{}(SortT{}) : SortT{} [constructor{}()]\n";
    let g_equation = "  axiom{} \\equals{SortS{}, SortS{}} (Lblg{}(inj{SortT{}, SortS{}}(X:SortT{})), \
                      inj{SortT{}, SortS{}}(Lblh{}(X:SortT{}))) [symbol-overload{}(Lblg{}(), Lblh{}())]\n";
    let g_of_c = "Lblg{}(Lblc{}())";
    let tie = equation("a", g_of_c, "") + &equation("a", "Lblb{}()", "");
    let equated = text(false, &format!("{g}{g_equation}{tie}"));
    let free = text(false, &format!("{g}{tie}"));
    let first = internal_term(&equated, g_of_c);
    // The load's reading of a definition where a constructor overloads a constructor, which
    // every default-mode run over it lists (`BackendDefinition::load_readings`): no step here
    // lifts or lowers through the overload axiom.
    let overload_equal = "overload-covered-arguments#overload-equal";

    let result = run(&equated, ReadingMode::Default);
    assert_eq!(ties(&result), [], "default");
    assert_eq!(halts(&result), [(first.clone(), None)], "default");
    assert_eq!(
        readings(&result),
        [
            "constructor-attribute-meaning#constructors-unless-equated",
            overload_equal
        ],
        "default"
    );
    let result = run(&equated, ReadingMode::Strict);
    assert_eq!(ties(&result), [], "strict");
    assert_eq!(
        halts(&result)
            .into_iter()
            .map(|(_, point)| point)
            .collect::<Vec<_>>(),
        [Some(OpenPoints::from(
            OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING
        ))],
        "strict"
    );
    assert_eq!(readings(&result), Vec::<String>::new(), "strict");

    for mode in MODES {
        let result = run(&free, mode);
        assert_eq!(
            ties(&result),
            [(
                internal_term(&free, "Lblf{}(Lbla{}())"),
                [
                    internal_term(&free, g_of_c),
                    internal_term(&free, "Lblb{}()")
                ],
                false,
                true,
            )],
            "{mode:?}"
        );
        assert_eq!(readings(&result), Vec::<String>::new(), "{mode:?}");
    }

    // Contrast: the same equated text with no tie, the second equation stating g(c) too. Equal
    // values are one set, so no reading of kk:t396 bears: both modes end at g(c), a default-mode
    // run listing only the load's reading. The stop and the reading above are the tie's.
    let agree = text(
        false,
        &format!(
            "{g}{g_equation}{}",
            equation("a", g_of_c, "") + &equation("a", g_of_c, "")
        ),
    );
    for (mode, listed) in [
        (ReadingMode::Default, vec![overload_equal]),
        (ReadingMode::Strict, vec![]),
    ] {
        let result = run(&agree, mode);
        assert_eq!(ties(&result), [], "{mode:?}");
        assert_eq!(
            halts(&result),
            [(internal_term(&agree, g_of_c), None)],
            "{mode:?}"
        );
        assert_eq!(readings(&result), listed, "{mode:?}");
    }
}

/// b and c apart by `constructor{}()` alone (no written apart sentence), neither heading an
/// equation: every reading of kk:t396-ctor-attribute-alone states two such constructors apart
/// (its (4) leaves open only no junk and constructors a sentence equates; a8's correction of
/// 2026-12-01), so the tie is recorded in strict mode as in default mode, and no reading is
/// taken.
#[test]
fn a_tie_apart_by_the_constructor_attribute_alone_is_recorded_in_both_modes() {
    let tie = text(
        false,
        &(equation("a", "Lblb{}()", "") + &equation("a", "Lblc{}()", "")),
    );
    for mode in MODES {
        let result = run(&tie, mode);
        assert_eq!(ties(&result), the_tie(&tie, false), "{mode:?}");
        assert_eq!(readings(&result), Vec::<String>::new(), "{mode:?}");
    }
}

/// `f(X0) = c requires f(X0) = asked`, X0 in a: the sibling's `requires` reaches the application
/// the tie is decided at.
fn equation_asking(asked: &str) -> String {
    format!(
        "  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\equals{{SortS{{}}, R}} (Lblf{{}}(X0:SortS{{}}), \
         Lbl{asked}{{}}()), \\and{{R}} (\\in{{SortS{{}}, R}} (X0:SortS{{}}, Lbla{{}}()), \
         \\top{{R}} ())), \\equals{{SortS{{}}, R}} (Lblf{{}}(X0:SortS{{}}), \\and{{SortS{{}}}} \
         (Lblc{{}}(), \\top{{SortS{{}}}} ()))) []\n"
    )
}

/// f(a) = b, and f(a) = c where f(a) = b: the tie's probe of the second equation decides its
/// `requires` through f(a) itself. That evaluation of f(a) applies the first equation and
/// probes the second again, whose `requires` at f(a) is then already being decided and is left
/// undecided, so the probes end at one nesting; the outer `requires` holds (b = b). That verdict
/// uses the instance X0 := a of an equation whose X0 occurs twice (its left side and its
/// `requires`), which is the equation's instance only where a denotes at most one element: a's
/// at-most-one part rests on kk:t400-ctor-functional's reading (a's written F1 states its
/// at-least part alone, ruling a8 of the equation-instance site), asked where the verdict rests on
/// it. a is also declared `functional{}()`, so that use asks kk:t397-functional-attribute-alone's
/// `functional-axiom` beside t400's `one-value`, the pair (t400 ruling a8 (ii): a constructor
/// declared `functional{}()` asks `functional-axiom` beside `one-value`, F1 written or not). So a default-mode run takes the pair, records it, and records the tie, not ground: it
/// holds under those readings only. A strict run stops there, open at both points together, and
/// records no tie. Contrast, differing only in the
/// `requires` (f(a) = c): every model gives f(a) the value b, so the second equation's `requires`
/// fails there, a refutation that holds in every reading of a's count, the sibling does not
/// apply, and the run ends at b with no tie and no reading in either mode.
#[test]
fn a_tie_whose_sibling_asks_for_the_application_itself_ends() {
    let holds = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation_asking("b")),
    );
    let fails = text(
        true,
        &(equation("a", "Lblb{}()", "") + &equation_asking("c")),
    );
    let result = run(&holds, ReadingMode::Default);
    let resting = the_tie(&holds, false)
        .into_iter()
        .map(|(application, values, owise, _)| (application, values, owise, false))
        .collect::<Vec<_>>();
    assert_eq!(ties(&result), resting, "default");
    assert_eq!(
        readings(&result),
        [
            "constructor-term-value-count#one-value",
            "functional-attribute-meaning#functional-axiom"
        ],
        "default"
    );
    let result = run(&holds, ReadingMode::Strict);
    assert_eq!(ties(&result), [], "strict");
    assert_eq!(
        halts(&result)
            .into_iter()
            .map(|(_, point)| point)
            .collect::<Vec<_>>(),
        [OpenPoints::of([
            OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
            OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
        ])],
        "strict"
    );
    for mode in MODES {
        let result = run(&fails, mode);
        assert_eq!(readings(&result), Vec::<String>::new(), "{mode:?}");
        assert_eq!(ties(&result), [], "{mode:?}");
        assert_eq!(
            halts(&result),
            [(internal_term(&fails, "Lblb{}()"), None)],
            "{mode:?}"
        );
    }
}

/// A run `start => r(tpow(2.0, 0.5))`, where `tpow` is `total` and hooked to `FLOAT.pow`: no
/// sentence of K's text and no decided row states `2.0 ^Float 0.5` (kk:t535-float-pow-exact
/// rules exact powers only), so the hook takes the declaration's reading
/// (kk:t296-total-silent-hook): `function{}()` beside `total{}()` states exactly one value, which
/// the hook does not compute, and it declines with that defined value, taking no reading and
/// stopping in no mode. The application is `Unspecified`, and `equations`, each written
/// `tpow(X0, X1) = rhs` for X0 in 2.0 and X1 in 0.5, give it its value, each attempt lasting to
/// the end of the lineage that takes its step.
///
/// (Moved by REACH: the vehicle was `tchr(55296)`, `STRING.chr` declared `total` at a surrogate's
/// number. Under string-surrogate-code-points' decided `scalar-values-only` that application has
/// no value, and `total{}()` beside `function{}()` states it one: the two meet, so a default-mode
/// run records the hook's contradiction of the declaration and a strict run stops at the point.
/// It is no `Unspecified` application any more, so it no longer reaches the tie probe.)
fn unspecified_text(equations: &[&str]) -> BackendDefinition {
    let mut source = String::from(
        "[]\nmodule M\n  \
         hooked-sort SortFloat{} [hook{}(\"FLOAT.Float\"), hasDomainValues{}()]\n  \
         sort SortK{} []\n  \
         hooked-symbol tpow{}(SortFloat{}, SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}(\"FLOAT.pow\")]\n  \
         hooked-symbol addFloat{}(SortFloat{}, SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}(\"FLOAT.add\")]\n  \
         symbol Lblstart{}() : SortK{} [constructor{}(), functional{}()]\n  \
         symbol Lblr{}(SortFloat{}) : SortK{} [constructor{}(), functional{}()]\n",
    );
    for rhs in equations {
        source.push_str(&format!(
            "  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\top{{R}} (), \\and{{R}} (\\in{{SortFloat{{}}, R}} \
             (X0:SortFloat{{}}, \\dv{{SortFloat{{}}}}(\"2.0\")), \\and{{R}} (\\in{{SortFloat{{}}, R}} \
             (X1:SortFloat{{}}, \\dv{{SortFloat{{}}}}(\"0.5\")), \\top{{R}} ()))), \
             \\equals{{SortFloat{{}}, R}} (tpow{{}}(X0:SortFloat{{}}, X1:SortFloat{{}}), \
             \\and{{SortFloat{{}}}} ({rhs}, \\top{{SortFloat{{}}}} ()))) []\n"
        ));
    }
    source.push_str(
        "  axiom{} \\rewrites{SortK{}} (Lblstart{}(), Lblr{}(tpow{}(\\dv{SortFloat{}}(\"2.0\"), \\dv{SortFloat{}}(\"0.5\")))) []\n\
         endmodule []\n",
    );
    load(&source)
}

fn run_start(definition: &BackendDefinition, mode: ReadingMode) -> ExecutionResult {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, "Lblstart{}()"),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
}

/// At an `Unspecified` application, a tie's probe of a sibling opens an attempt of its own on the
/// application while the attempt of the equation that applied is still open, nested in it. Once
/// the probe returns, the application is still on the stack at the outer attempt's depth, so
/// where that attempt's lineage reaches the application again (`tpow(2.0, 0.5) =
/// 1.0 +Float tpow(2.0, 0.5)`) it finds it there: the attempt states the application through
/// itself and fails, and the other equation gives the value 7.0, whichever is written first.
/// The probe's value, `1.0 +Float tpow(2.0, 0.5)`, is not decided apart from 7.0, so no tie is
/// recorded. Contrast, differing only in that value: a sibling stating 8.0, apart from 7.0,
/// records the tie at the same application.
#[test]
fn a_tie_probe_at_an_unspecified_application_leaves_the_open_attempt_on_the_stack() {
    let recurring =
        r#"addFloat{}(\dv{SortFloat{}}("1.0"), tpow{}(X0:SortFloat{}, X1:SortFloat{}))"#;
    let value = r#"\dv{SortFloat{}}("7.0")"#;
    let other = r#"\dv{SortFloat{}}("8.0")"#;
    for equations in [[recurring, value], [value, recurring]] {
        let definition = unspecified_text(&equations);
        for mode in MODES {
            let result = run_start(&definition, mode);
            assert_eq!(ties(&result), [], "{equations:?} {mode:?}");
            assert_eq!(
                halts(&result),
                [(
                    internal_term(&definition, &format!("Lblr{{}}({value})")),
                    None
                )],
                "{equations:?} {mode:?}"
            );
        }
    }
    let tie = unspecified_text(&[value, other]);
    for mode in MODES {
        assert_eq!(
            ties(&run_start(&tie, mode)),
            [(
                internal_term(
                    &tie,
                    r#"tpow{}(\dv{SortFloat{}}("2.0"), \dv{SortFloat{}}("0.5"))"#
                ),
                [internal_term(&tie, value), internal_term(&tie, other)],
                false,
                true,
            )],
            "{mode:?}"
        );
    }
}

/// g, a function of one integer, with the equation g(X) = 0 requires X ==Int 0 and the sibling
/// g(X) = 1 requires `sibling` (a KORE Boolean term over X), of one priority group; the run is
/// `d => w(g(0))`.
fn probed_text(sibling: &str) -> BackendDefinition {
    let condition = |requires: &str, rhs: i64| {
        format!(
            "  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\equals{{SortBool{{}}, R}} ({requires}, \
             \\dv{{SortBool{{}}}}(\"true\")), \\and{{R}} (\\in{{SortInt{{}}, R}} (X0:SortInt{{}}, \
             X:SortInt{{}}), \\top{{R}} ())), \\equals{{SortInt{{}}, R}} (Lblg{{}}(X0:SortInt{{}}), \
             \\and{{SortInt{{}}}} (\\dv{{SortInt{{}}}}(\"{rhs}\"), \\top{{SortInt{{}}}} ()))) []\n"
        )
    };
    let source = format!(
        r#"[]
module M
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort SortS{{}} []
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblw{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblg{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
  hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
  hooked-symbol neInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.ne"), smt-hook{{}}("distinct")]
  hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
  hooked-symbol divInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
    [function{{}}(), hook{{}}("INT.tdiv"), smt-hook{{}}("div")]
  hooked-symbol andBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.and"), smt-hook{{}}("and")]
  hooked-symbol orBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.or"), smt-hook{{}}("or")]
  hooked-symbol notBool{{}}(SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.not"), smt-hook{{}}("not")]
{first}{second}  axiom{{}} \rewrites{{SortS{{}}}} (Lbld{{}}(), Lblw{{}}(Lblg{{}}(\dv{{SortInt{{}}}}("0")))) []
endmodule []
"#,
        first = condition(r#"eqInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#, 0),
        second = condition(sibling, 1),
    );
    load(&source)
}

/// The (operator, outcome, head) of each short-circuit reading the run listed.
fn short_circuit_readings(result: &ExecutionResult) -> Vec<(String, String, String)> {
    result
        .short_circuit_readings
        .iter()
        .map(|reading| {
            (
                reading.operator.as_deref().unwrap_or_default().to_owned(),
                format!("{:?}", reading.outcome),
                reading.head.as_deref().unwrap_or_default().to_owned(),
            )
        })
        .collect()
}

/// At g(0) the first equation applies, and the tie check tries the sibling. A sibling whose
/// `requires` is `X =/=Int 0 andBool 1 /Int X >Int 0` is `false` there under a reading that skips
/// the right operand and `\bottom` strictly (1 /Int 0 is undefined); neither is `true`, so the
/// sibling applies in neither reading, the run is the same in both, and no reading is listed:
/// the conjunction is the positive conjunct chain of the condition's predicate
/// (kk:t01-rule-applies, kk:t123-req-and; `simplify::ConjunctLink`). Contrast, the readings
/// parting at the sibling: `X ==Int 0 orBool 1 /Int X >Int 0` is `true` where the right operand
/// is skipped and `\bottom` strictly, and `notBool` of the conjunction above is `true` where it
/// is skipped: each would apply the sibling only in the skipping reading, so the operand's
/// strict reading is listed, in both modes.
#[test]
fn a_sibling_requires_decided_false_by_a_conjunct_lists_no_reading() {
    let x = "X:SortInt{}";
    let zero = r#"\dv{SortInt{}}("0")"#;
    let undefined = format!(r#"gtInt{{}}(divInt{{}}(\dv{{SortInt{{}}}}("1"), {x}), {zero})"#);
    let conjunction = format!("andBool{{}}(neInt{{}}({x}, {zero}), {undefined})");
    let chain = probed_text(&conjunction);
    let disjunction = probed_text(&format!("orBool{{}}(eqInt{{}}({x}, {zero}), {undefined})"));
    let negated = probed_text(&format!("notBool{{}}({conjunction})"));
    let listed = |operator: &str| {
        vec![(
            operator.to_owned(),
            "Undefined".to_owned(),
            "gtInt".to_owned(),
        )]
    };
    for mode in MODES {
        let result = run(&chain, mode);
        assert_eq!(short_circuit_readings(&result), [], "{mode:?}");
        assert_eq!(ties(&result), [], "{mode:?}");
        assert_eq!(
            result
                .leaves
                .iter()
                .map(|leaf| leaf.pattern.term.clone())
                .collect::<Vec<_>>(),
            [internal_term(&chain, r#"Lblw{}(\dv{SortInt{}}("0"))"#)],
            "{mode:?}"
        );
        assert_eq!(
            short_circuit_readings(&run(&disjunction, mode)),
            listed("BOOL.or"),
            "{mode:?}"
        );
        assert_eq!(
            short_circuit_readings(&run(&negated, mode)),
            listed("BOOL.and"),
            "{mode:?}"
        );
    }
}
