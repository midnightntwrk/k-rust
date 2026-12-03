//! A rewrite rule's `requires` written as a frontend's condition encoding `\equals{Bool, S}(P,
//! true)` with `P` not a term, which krust reads as "`P` holds": `true` among the values `P`
//! denotes, where the written equality states that `P` denotes `true` alone. Where `P` may denote
//! two values the encoding reads a registry row at its default, `can-evaluate-to-true`:
//! `requires-predicate-at-bool` (kk:t307-req-predicate-at-bool) where `P` is a predicate at Bool,
//! `requires-of-several-values-or` (kk:t125-req-or) where `P` is a connective over terms. A run in
//! default mode records the reading on every leaf whose path applied such a rule; a strict run
//! stops there, taking none. Where `P` is refuted both readings agree and nothing is read; a
//! plain Boolean `requires`, decided or contingent, and kompile's `#Or` requires, conjoined with a
//! free Bool variable, which states the reading itself, read nothing.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::open_point::{OpenPoint, OpenPoints, ReadingMode};
use k_rust_backend::rewrite::{ExecutionOptions, HaltReason, IndeterminateReason, Pattern};
use k_rust_backend::smt::SmtSolver;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

/// `gt(X) => done() requires #Top`, kk:t307's `gt`: a predicate at Bool that holds everywhere.
const GT_TOP: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gt{}(X:SortInt{}), \equals{SortBool{}, SortCmd{}}(\top{SortBool{}}(), \dv{SortBool{}}("true"))), done{}()) [label{}("gt-top")]"#;

/// `gc(X) => done() requires #Ceil(1 /Int X)`, kk:t307's `gc`: a predicate at Bool that holds
/// where `X` is not 0.
const GC_CEIL: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gc{}(X:SortInt{}), \equals{SortBool{}, SortCmd{}}(\ceil{SortInt{}, SortBool{}}(divInt{}(\dv{SortInt{}}("1"), X:SortInt{})), \dv{SortBool{}}("true"))), done{}()) [label{}("gc-ceil")]"#;

/// `go(X) => done() requires X >Int 0 #Or X <Int -5`, written as the encoding of the disjunction
/// with no free Bool variable: it denotes `true` and `false` where exactly one comparison holds.
const GO_OR: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(go{}(X:SortInt{}), \equals{SortBool{}, SortCmd{}}(\or{SortBool{}}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), ltInt{}(X:SortInt{}, \dv{SortInt{}}("-5"))), \dv{SortBool{}}("true"))), done{}()) [label{}("go-or")]"#;

/// kompile's writing of kk:t125-req-or's rule: the disjunction conjoined with a free Bool
/// variable `G`, an intersection with one value at each valuation, so the written equality and
/// the encoding's reading agree, and the sentence itself states `can-evaluate-to-true`.
const GK_OR_FREE: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gk{}(X:SortInt{}), \equals{SortBool{}, SortCmd{}}(\and{SortBool{}}(\or{SortBool{}}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), ltInt{}(X:SortInt{}, \dv{SortInt{}}("-5"))), G:SortBool{}), \dv{SortBool{}}("true"))), done{}()) [label{}("gk-or-free")]"#;

/// `gp(X) => done() requires X >Int 0`: a Boolean term, one value at each valuation.
const GP_PLAIN: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gp{}(X:SortInt{}), \equals{SortBool{}, SortCmd{}}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true"))), done{}()) [label{}("gp-plain")]"#;

/// `gb(X) => #Bottom requires #Top`: a predicate requires that holds, and a right-hand side that
/// builds no term. That the rule applies, so that the rule of priority 60 is not tried, rests on
/// `can-evaluate-to-true` as a built result does.
const GB_BOTTOM: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gb{}(X:SortInt{}), \equals{SortBool{}, SortCmd{}}(\top{SortBool{}}(), \dv{SortBool{}}("true"))), \bottom{SortCmd{}}()) [label{}("gb-bottom")]"#;

/// `gn(X) => done() requires #Not(X >Int 0)`, kk:t235-req-not-term's rule, settled: it holds
/// exactly where the comparison is `false`, and reads no row.
const GN_NOT: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gn{}(X:SortInt{}), \equals{SortBool{}, SortCmd{}}(\not{SortBool{}}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0"))), \dv{SortBool{}}("true"))), done{}()) [label{}("gn-not")]"#;

/// `gq(X) => done()` whose requires negates the encoding of `#Top`: the slot's reading refutes it
/// everywhere, the written equality holding nowhere makes it hold everywhere, so the attempt
/// rests on the row wherever the left side matches.
const GQ_NEGATED: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gq{}(X:SortInt{}), \not{SortCmd{}}(\equals{SortBool{}, SortCmd{}}(\top{SortBool{}}(), \dv{SortBool{}}("true")))), done{}()) [label{}("gq-negated")]"#;

/// `h(X) => other()` at priority 60 for each head `h`, tried where the rule of priority 50 does
/// not apply.
const OTHERS: [&str; 8] = [
    r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gn{}(X:SortInt{}), \top{SortCmd{}}()), other{}()) [priority{}("60"), label{}("gn-other")]"#,
    r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gq{}(X:SortInt{}), \top{SortCmd{}}()), other{}()) [priority{}("60"), label{}("gq-other")]"#,
    r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gb{}(X:SortInt{}), \top{SortCmd{}}()), other{}()) [priority{}("60"), label{}("gb-other")]"#,
    r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gt{}(X:SortInt{}), \top{SortCmd{}}()), other{}()) [priority{}("60"), label{}("gt-other")]"#,
    r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gc{}(X:SortInt{}), \top{SortCmd{}}()), other{}()) [priority{}("60"), label{}("gc-other")]"#,
    r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(go{}(X:SortInt{}), \top{SortCmd{}}()), other{}()) [priority{}("60"), label{}("go-other")]"#,
    r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gk{}(X:SortInt{}), \top{SortCmd{}}()), other{}()) [priority{}("60"), label{}("gk-other")]"#,
    r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(gp{}(X:SortInt{}), \top{SortCmd{}}()), other{}()) [priority{}("60"), label{}("gp-other")]"#,
];

fn load() -> BackendDefinition {
    let mut text = String::from(
        r#"[]
module M
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortCmd{} []
  symbol gt{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol gc{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol go{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol gk{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol gp{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol gb{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol gn{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol gq{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol done{}() : SortCmd{} [constructor{}(), functional{}()]
  symbol other{}() : SortCmd{} [constructor{}(), functional{}()]
  hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
  hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
  hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
  hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
  axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(divInt{}(I1:SortInt{}, I2:SortInt{})), \and{R}(\equals{SortBool{}, R}(neInt{}(I2:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \top{R}()))) [label{}("ceil-div"), simplification{}()]
"#,
    );
    for rule in [
        GT_TOP, GC_CEIL, GO_OR, GK_OR_FREE, GP_PLAIN, GB_BOTTOM, GN_NOT, GQ_NEGATED,
    ]
    .into_iter()
    .chain(OTHERS)
    {
        text.push_str("  ");
        text.push_str(rule);
        text.push('\n');
    }
    text.push_str("endmodule []\n");
    BackendDefinition::internalize(&parse_definition(&text).expect("the text parses"), "M")
        .expect("the text loads")
}

/// How a leaf halted, as far as these tests tell them apart.
#[derive(Debug, Eq, PartialEq)]
enum Halt {
    /// The open points of parameters, taking no reading of them.
    Open(OpenPoints),
    /// Any other halt.
    Other,
}

/// A leaf: its term as the internal term prints, its readings as (parameter, reading), and how
/// it halted.
type Leaf = (String, Vec<(&'static str, &'static str)>, Halt);

/// The leaves of the run from `term` in `mode`, one step deep, asking `solver`.
fn run(
    definition: &BackendDefinition,
    term: &str,
    mode: ReadingMode,
    solver: &dyn SmtSolver,
) -> Vec<Leaf> {
    let result = k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, term),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            max_depth: 1,
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        solver,
    );
    let mut leaves = result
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
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                        points, ..
                    }) => Halt::Open(*points),
                    _ => Halt::Other,
                },
            )
        })
        .collect::<Vec<_>>();
    leaves.sort_by(|left, right| left.0.cmp(&right.0));
    leaves
}

fn printed(definition: &BackendDefinition, term: &str) -> String {
    format!("{:?}", internal_term(definition, term))
}

const PREDICATE_AT_BOOL: (&str, &str) = ("requires-predicate-at-bool", "can-evaluate-to-true");
const SEVERAL_VALUES: (&str, &str) = ("requires-of-several-values-or", "can-evaluate-to-true");

/// kk:t400-ctor-functional's `one-value` and kk:t397's `functional-axiom`. T400-END: each leaf of
/// these one-step runs is a depth-bound end at `done()` or `other()`, a `functional{}()`
/// constructor its rule wrote, so it rests on that constructor's count: a default-mode run
/// records the pair there, and a strict one keeps the leaf, carrying the count's open point on
/// its depth bound ([`Halt::Other`]). Neither is a reading of the `requires` these tests are
/// about.
const END_COUNT: [(&str, &str); 2] = [
    ("constructor-term-value-count", "one-value"),
    ("functional-attribute-meaning", "functional-axiom"),
];

/// `readings` beside the pair a run in `mode` records at an end ([`END_COUNT`]), in the order a
/// leaf lists them (by parameter): the pair in default mode, nothing in strict mode.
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

/// `leaves` of a strict run, each with the readings a default-mode run records beside its own at
/// the end ([`with_end_count`]): equal to the default-mode run's leaves where nothing but the
/// end's count tells the modes apart. Only the symbolic runs, which ask Z3, compare so.
#[cfg(feature = "z3")]
fn with_end_counts(leaves: Vec<Leaf>) -> Vec<Leaf> {
    leaves
        .into_iter()
        .map(|(term, readings, halt)| (term, with_end_count(ReadingMode::Default, &readings), halt))
        .collect()
}

fn at(head: &str, value: i64) -> String {
    format!(r#"{head}{{}}(\dv{{SortInt{{}}}}("{value}"))"#)
}

/// kk:t307's `gt(0)` and `gc(1)`: the predicate requires holds, decided, so the rule applies by
/// `can-evaluate-to-true` and steps to `done()`, where `evaluates-to-true` would step to
/// `other()`. A default run records `requires-predicate-at-bool` on the leaf; a strict run stops
/// at the subject, taking no reading.
#[test]
fn a_predicate_requires_that_holds_reads_requires_predicate_at_bool() {
    let definition = load();
    let solver = k_rust_backend::smt::NoSolver;
    let done = printed(&definition, "done{}()");
    for subject in [at("gt", 0), at("gc", 1)] {
        assert_eq!(
            run(&definition, &subject, ReadingMode::Default, &solver),
            [(
                done.clone(),
                with_end_count(ReadingMode::Default, &[PREDICATE_AT_BOOL]),
                Halt::Other
            )],
            "{subject}"
        );
        assert_eq!(
            run(&definition, &subject, ReadingMode::Strict, &solver),
            [(
                printed(&definition, &subject),
                vec![],
                Halt::Open(OpenPoint::REQUIRES_PREDICATE_AT_BOOL.into())
            )],
            "{subject}"
        );
    }
}

/// `gb(0)`: the rule of priority 50 applies by `can-evaluate-to-true` and builds `#Bottom`, so the
/// rule of priority 60 is not tried and `other()` is no leaf; under `evaluates-to-true` it would
/// be. A strict run stops at the subject, taking no reading.
#[test]
fn a_predicate_requires_whose_rule_builds_bottom_reads_requires_predicate_at_bool() {
    let definition = load();
    let solver = k_rust_backend::smt::NoSolver;
    let subject = at("gb", 0);
    let other = printed(&definition, "other{}()");
    let default = run(&definition, &subject, ReadingMode::Default, &solver);
    assert!(
        !default.is_empty()
            && default
                .iter()
                .all(|(term, readings, _)| *term != other && readings.contains(&PREDICATE_AT_BOOL)),
        "{default:#?}"
    );
    assert_eq!(
        run(&definition, &subject, ReadingMode::Strict, &solver),
        [(
            printed(&definition, &subject),
            vec![],
            Halt::Open(OpenPoint::REQUIRES_PREDICATE_AT_BOOL.into())
        )]
    );
}

/// `gq(0)`: the negated encoding is refuted by the slot's reading, so the rule of priority 60
/// gives `other()`; that the rule of priority 50 does not apply rests on the row, recorded on the
/// leaf, and a strict run stops at the subject.
#[test]
fn a_negated_predicate_requires_reads_the_row_wherever_its_rule_matches() {
    let definition = load();
    let solver = k_rust_backend::smt::NoSolver;
    let subject = at("gq", 0);
    assert_eq!(
        run(&definition, &subject, ReadingMode::Default, &solver),
        [(
            printed(&definition, "other{}()"),
            with_end_count(ReadingMode::Default, &[PREDICATE_AT_BOOL]),
            Halt::Other
        )]
    );
    assert_eq!(
        run(&definition, &subject, ReadingMode::Strict, &solver),
        [(
            printed(&definition, &subject),
            vec![],
            Halt::Open(OpenPoint::REQUIRES_PREDICATE_AT_BOOL.into())
        )]
    );
}

/// `go(1)` and `go(-10)`: the disjunction over two comparisons denotes `true` and `false`, so the
/// rule applies by `can-evaluate-to-true`, recorded as `requires-of-several-values-or`; a strict
/// run stops there.
#[test]
fn a_disjunction_over_terms_reads_requires_of_several_values_or() {
    let definition = load();
    let solver = k_rust_backend::smt::NoSolver;
    let done = printed(&definition, "done{}()");
    for subject in [at("go", 1), at("go", -10)] {
        assert_eq!(
            run(&definition, &subject, ReadingMode::Default, &solver),
            [(
                done.clone(),
                with_end_count(ReadingMode::Default, &[SEVERAL_VALUES]),
                Halt::Other
            )],
            "{subject}"
        );
        assert_eq!(
            run(&definition, &subject, ReadingMode::Strict, &solver),
            [(
                printed(&definition, &subject),
                vec![],
                Halt::Open(OpenPoint::REQUIRES_OF_SEVERAL_VALUES_OR.into())
            )],
            "{subject}"
        );
    }
}

/// Where the encoded condition is refuted (`gc(0)`, `go(0)`) both readings agree that the rule
/// does not apply; a plain Boolean `requires` (`gp(1)`, `gp(0)`) denotes one value; and kompile's
/// writing with a free Bool variable (`gk(1)`) states `can-evaluate-to-true` itself. None reads a
/// row: each mode gives the same leaves, with no reading but the end's count ([`END_COUNT`])
/// where the run reaches an end.
#[test]
fn a_refuted_or_one_valued_requires_reads_nothing() {
    let definition = load();
    let solver = k_rust_backend::smt::NoSolver;
    let other = printed(&definition, "other{}()");
    let done = printed(&definition, "done{}()");
    for (subject, end) in [
        (at("gc", 0), &other),
        (at("go", 0), &other),
        (at("gp", 1), &done),
        (at("gp", 0), &other),
        (at("gn", 0), &done),
        (at("gn", 1), &other),
    ] {
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                run(&definition, &subject, mode, &solver),
                [(end.clone(), with_end_count(mode, &[]), Halt::Other)],
                "{subject} {mode:?}"
            );
        }
    }
    let free = at("gk", 1);
    let default = run(&definition, &free, ReadingMode::Default, &solver);
    // Without a solver the run does not step `gk(1)`: its leaf is the start, no end, and owes no
    // count, so nothing at all is read there.
    assert_eq!(
        default,
        run(&definition, &free, ReadingMode::Strict, &solver),
        "{default:#?}"
    );
    assert!(
        default.iter().all(|(_, readings, halt)| readings.is_empty()
            && !matches!(
                halt,
                Halt::Open(points)
                    if points.contains(OpenPoint::REQUIRES_OF_SEVERAL_VALUES_OR)
                        || points.contains(OpenPoint::REQUIRES_PREDICATE_AT_BOOL)
            )),
        "{default:#?}"
    );
}

/// The steps from a symbolic subject, which ask Z3.
#[cfg(feature = "z3")]
mod symbolic {
    use super::*;
    use k_rust_backend::smt::Z3Solver;

    /// `gc(Y)`: the predicate requires is contingent, so the rule applies where `Y` is not 0, and
    /// the rule of priority 60 at `Y = 0`. Both leaves record `requires-predicate-at-bool`: the
    /// remainder's condition `Y = 0` is the complement of where the rule applies by
    /// `can-evaluate-to-true`, derived from that candidate's work, and under `evaluates-to-true`
    /// the step would give `other()` at every `Y`, no leaf of condition `Y = 0`. A strict run
    /// stops at `gc(Y)`.
    #[test]
    fn a_contingent_predicate_requires_reads_the_row_where_it_applies() {
        let definition = load();
        let solver = Z3Solver::new(&definition).expect("Z3 starts");
        let subject = "gc{}(Y:SortInt{})";
        let mut expected = vec![
            (
                printed(&definition, "done{}()"),
                with_end_count(ReadingMode::Default, &[PREDICATE_AT_BOOL]),
                Halt::Other,
            ),
            (
                printed(&definition, "other{}()"),
                with_end_count(ReadingMode::Default, &[PREDICATE_AT_BOOL]),
                Halt::Other,
            ),
        ];
        expected.sort_by(|left, right| left.0.cmp(&right.0));
        assert_eq!(
            run(&definition, subject, ReadingMode::Default, &solver),
            expected
        );
        assert_eq!(
            run(&definition, subject, ReadingMode::Strict, &solver),
            [(
                printed(&definition, subject),
                vec![],
                Halt::Open(OpenPoint::REQUIRES_PREDICATE_AT_BOOL.into())
            )]
        );
    }

    /// kompile's writing `gk(1)`, its free Bool variable read by the solver: the rule applies, as
    /// the written sentence states, and reads no row, only the end's count ([`END_COUNT`]).
    #[test]
    fn kompiles_or_requires_with_a_free_bool_variable_applies_and_reads_nothing() {
        let definition = load();
        let solver = Z3Solver::new(&definition).expect("Z3 starts");
        let subject = at("gk", 1);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let leaves = run(&definition, &subject, mode, &solver);
            assert!(
                leaves
                    .iter()
                    .all(|(_, readings, halt)| *readings == with_end_count(mode, &[])
                        && !matches!(
                            halt,
                            Halt::Open(points)
                                if points.contains(OpenPoint::REQUIRES_OF_SEVERAL_VALUES_OR)
                                    || points.contains(OpenPoint::REQUIRES_PREDICATE_AT_BOOL)
                        )),
                "{leaves:#?}"
            );
            assert!(
                leaves
                    .iter()
                    .any(|(term, _, _)| *term == printed(&definition, "done{}()")),
                "{leaves:#?}"
            );
        }
    }

    /// `gp(Y)`: a plain Boolean `requires`, contingent, splits the subject at `Y >Int 0` and reads
    /// no row: strict and default mode give the same two leaves, with no reading but the end's
    /// count ([`END_COUNT`]).
    #[test]
    fn a_contingent_plain_requires_reads_nothing() {
        let definition = load();
        let solver = Z3Solver::new(&definition).expect("Z3 starts");
        let subject = "gp{}(Y:SortInt{})";
        let default = run(&definition, subject, ReadingMode::Default, &solver);
        assert_eq!(default.len(), 2, "{default:#?}");
        assert!(
            default.iter().all(|(_, readings, halt)| *readings
                == with_end_count(ReadingMode::Default, &[])
                && *halt == Halt::Other),
            "{default:#?}"
        );
        assert_eq!(
            with_end_counts(run(&definition, subject, ReadingMode::Strict, &solver)),
            default
        );
    }
}
