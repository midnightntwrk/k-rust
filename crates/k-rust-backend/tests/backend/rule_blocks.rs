//! A rule whose left side matches and whose `requires` holds, but whose right side has no value
//! there, beside a rule of a larger priority number (kk:t03-applied-rule-blocks): whether it
//! blocks that rule is the parameter `rule-blocks-with-undefined-result`. Under its default,
//! `applied-blocks`, `a(0)` has no successor; under `undefined-rhs-does-not-block` it steps to
//! `c(0)`. A step at such an instance answers the parameter's open point in strict mode (and
//! with no reading scope open, as a bare step has), and in default mode takes `applied-blocks`
//! and records it on what it gives. Where no rule of a larger number may apply there, or the
//! result is emptied by the `ensures` alone with the right side defined, both readings give the
//! same successors, and the step takes no reading in either mode.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::diagnostic::BackendDiagnostic;
use k_rust_backend::fresh::FreshCounter;
use k_rust_backend::open_point::{OpenPoint, ParameterReading, ReadingMode, ReadingScope};
use k_rust_backend::rewrite::{
    ExecutionMode, ExecutionOptions, HaltReason, IndeterminateReason, Pattern, RewriteResult,
    execute, rewrite_step, rewrite_step_sequential_with_solver,
};
use k_rust_backend::smt::NoSolver;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

/// t03's first rule: `a(X) => b(10 /Int X)` at priority 40, whose right side has no value at
/// `X = 0`.
const DIVIDES: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{})))) [priority{}("40"), label{}("divides")]"#;

/// `a(X) => b(X) ensures X ==Int 1` at priority 40: its right side has a value everywhere, and
/// its `ensures` empties its result at every `X` but 1.
const ENSURES_ONE: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(b{}(X:SortInt{}), \equals{SortBool{}, SortCmd{}}(eqInt{}(X:SortInt{}, \dv{SortInt{}}("1")), \dv{SortBool{}}("true")))) [priority{}("40"), label{}("ensures-one")]"#;

/// t03's second rule: `a(X) => c(X)`, at the unstated 50.
const FALLBACK: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), c{}(X:SortInt{})))  [label{}("fallback")]"#;

/// `d(X) => c(X)`, at the unstated 50: a rule of a larger number whose left side matches no
/// instance of `a(_)`.
const ELSEWHERE: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), d{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), c{}(X:SortInt{})))  [label{}("elsewhere")]"#;

/// `a(1) => c(1)`, at the unstated 50: a rule of a larger number stored with t03's, whose left
/// side matches `a(1)` alone.
const AT_ONE_LATER: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(\dv{SortInt{}}("1"))), \and{SortCmd{}}(\top{SortCmd{}}(), c{}(\dv{SortInt{}}("1"))))  [label{}("at-one-later")]"#;

/// `td`, declared `total`, whose one equation `td(X) = 10 /Int X` has no value at `X = 0`: the
/// claim is contradicted there.
const TOTAL_TD: [&str; 2] = [
    r#"symbol td{}(SortInt{}) : SortInt{} [function{}(), total{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(td{}(X0:SortInt{}), \and{SortInt{}}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{}), \top{SortInt{}}()))) [label{}("td")]"#,
];

/// `a(X) => b(td(X))` at priority 40: the step trusts `td`'s `total` claim, so it shows the right
/// side defined without deciding an obligation, and only the successor's normalization finds
/// it `\bottom` at `X = 0`.
const TRUSTED: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(td{}(X:SortInt{})))) [priority{}("40"), label{}("trusted")]"#;

/// `g`, partial, whose one equation `g(X) = 10 /Int X` has no value at `X = 0`, and the ceil
/// lemma `\ceil(g(X)) = \top`, which states every application of `g` defined: the lemma is
/// contradicted at `g(0)`, where `g`'s own equation gives `\bottom`.
const CEIL_G: [&str; 3] = [
    r#"symbol g{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(g{}(X0:SortInt{}), \and{SortInt{}}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{}), \top{SortInt{}}()))) [label{}("g")]"#,
    r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(g{}(X:SortInt{})), \and{R}(\top{R}(), \top{R}()))) [label{}("ceil-g"), simplification{}()]"#,
];

/// `a(X) => b(g(X))` at priority 40: the step trusts the ceil lemma of `g`, so it shows the right
/// side defined without deciding an obligation, and only the successor's normalization finds it
/// `\bottom` at `X = 0`.
const TRUSTED_CEIL: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(g{}(X:SortInt{})))) [priority{}("40"), label{}("trusted-ceil")]"#;

/// `g2`, partial, whose one equation `g2(X) = 10 /Int X` has no value at `X = 0`, and the ceil
/// lemma `\ceil(g2(X)) = (X =/=Int 5)`, which states `g2(0)` defined once its condition is
/// simplified: the lemma is contradicted at `g2(0)`.
const CEIL_G_GUARDED: [&str; 3] = [
    r#"symbol g2{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(g2{}(X0:SortInt{}), \and{SortInt{}}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{}), \top{SortInt{}}()))) [label{}("g2")]"#,
    r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(g2{}(X:SortInt{})), \and{R}(\equals{SortBool{}, R}(neInt{}(X:SortInt{}, \dv{SortInt{}}("5")), \dv{SortBool{}}("true")), \top{R}()))) [label{}("ceil-g2"), simplification{}()]"#,
];

/// `a(X) => b(g2(X))` at priority 40: its obligation `X =/=Int 5` is decided `\top` at `X = 0`.
const TRUSTED_GUARDED_CEIL: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(g2{}(X:SortInt{})))) [priority{}("40"), label{}("trusted-guarded-ceil")]"#;

/// `h`, partial, whose one equation `h(X) = X +Int 1` has a value everywhere, and the ceil lemma
/// `\ceil(h(X)) = \top`, which is then true.
const CEIL_H: [&str; 4] = [
    r#"hooked-symbol plusInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]"#,
    r#"symbol h{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(h{}(X0:SortInt{}), \and{SortInt{}}(plusInt{}(X:SortInt{}, \dv{SortInt{}}("1")), \top{SortInt{}}()))) [label{}("h")]"#,
    r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(h{}(X:SortInt{})), \and{R}(\top{R}(), \top{R}()))) [label{}("ceil-h"), simplification{}()]"#,
];

/// `a(X) => b(h(X))` at priority 40, shown defined by `h`'s ceil lemma.
const TRUSTED_TRUE_CEIL: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(h{}(X:SortInt{})))) [priority{}("40"), label{}("trusted-true-ceil")]"#;

/// `modInt` (`INT.tmod`, defined exactly where its modulus is not 0) and the ceil lemma
/// `\ceil(I1 %Int I2) = \top`, which states every application of `modInt` defined: no equation of
/// the definition rewrites `5 %Int 0`, and the hook's own evaluation gives it no value there.
const CEIL_MOD: [&str; 2] = [
    r#"hooked-symbol modInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.tmod"), smt-hook{}("mod")]"#,
    r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(modInt{}(I1:SortInt{}, I2:SortInt{})), \and{R}(\top{R}(), \top{R}()))) [label{}("ceil-mod"), simplification{}("10")]"#,
];

/// `lh(I) = I %Int 0`, and `lh(I) = I` otherwise: every right side of `lh` is defined under the
/// lemma `ceil-mod`, which the first one's hook contradicts at every argument.
const LH_MOD_ZERO: [&str; 3] = [
    r#"symbol lh{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(lh{}(X0:SortInt{}), \and{SortInt{}}(modInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \top{SortInt{}}()))) [label{}("lh")]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(lh{}(X0:SortInt{}), \and{SortInt{}}(X:SortInt{}, \top{SortInt{}}()))) [label{}("lh-owise"), owise{}()]"#,
];

/// `lh(I) = I %Int 2`, and `lh(I) = I` otherwise: the lemma `ceil-mod` holds at every
/// application `lh`'s equations reach.
const LH_MOD_TWO: [&str; 3] = [
    r#"symbol lh{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(lh{}(X0:SortInt{}), \and{SortInt{}}(modInt{}(X:SortInt{}, \dv{SortInt{}}("2")), \top{SortInt{}}()))) [label{}("lh")]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(lh{}(X0:SortInt{}), \and{SortInt{}}(X:SortInt{}, \top{SortInt{}}()))) [label{}("lh-owise"), owise{}()]"#,
];

/// The ceil lemma `\ceil(I1 /Int I2) = \top`, beside the definition's `ceil-div`, which it
/// contradicts wherever `I2` is 0; and `ld(I) = I /Int 0`, and `ld(I) = I` otherwise.
const CEIL_DIV_TOP: [&str; 4] = [
    r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(divInt{}(I1:SortInt{}, I2:SortInt{})), \and{R}(\top{R}(), \top{R}()))) [label{}("ceil-div-top"), simplification{}("10")]"#,
    r#"symbol ld{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(ld{}(X0:SortInt{}), \and{SortInt{}}(divInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \top{SortInt{}}()))) [label{}("ld")]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(ld{}(X0:SortInt{}), \and{SortInt{}}(X:SortInt{}, \top{SortInt{}}()))) [label{}("ld-owise"), owise{}()]"#,
];

/// `a(X) => b(lh(X))` at priority 40, whose right side the step decides at its instance.
const TRUSTED_MOD: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(lh{}(X:SortInt{})))) [priority{}("40"), label{}("trusted-mod")]"#;

/// `a(X) => b(X %Int 0)` at priority 40, shown defined by `ceil-mod`.
const TRUSTED_MOD_ZERO: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(modInt{}(X:SortInt{}, \dv{SortInt{}}("0"))))) [priority{}("40"), label{}("trusted-mod-zero")]"#;

/// `a(X) => b(ld(X))` at priority 40, whose right side the step decides at its instance.
const TRUSTED_DIV: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(ld{}(X:SortInt{})))) [priority{}("40"), label{}("trusted-div")]"#;

/// `a(1) => d(1)` at priority 30, before the others: on a symbolic `a(Y)` it leaves the
/// remainder `Y =/= 1` to the rules of priority 40 and 50.
#[cfg(feature = "z3")]
const AT_ONE: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(\dv{SortInt{}}("1"))), \and{SortCmd{}}(\top{SortCmd{}}(), d{}(\dv{SortInt{}}("1"))))  [priority{}("30"), label{}("at-one")]"#;

/// The text of t03 over constructors `a`, `b`, `c`, `d` of `Int`, with the partial `divInt`
/// (`INT.tdiv`, defined exactly where its divisor is not 0), the total `eqInt` and `neInt`, and
/// `rules`.
fn load(rules: &[&str]) -> BackendDefinition {
    let mut text = String::from(
        r#"[]
module M
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortCmd{} []
  symbol a{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol b{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol c{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol d{}(SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
  hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
  hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
  axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(divInt{}(I1:SortInt{}, I2:SortInt{})), \and{R}(\equals{SortBool{}, R}(neInt{}(I2:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \top{R}()))) [label{}("ceil-div"), simplification{}()]
"#,
    );
    for rule in rules {
        text.push_str("  ");
        text.push_str(rule);
        text.push('\n');
    }
    text.push_str("endmodule []\n");
    BackendDefinition::internalize(&parse_definition(&text).expect("the text parses"), "M")
        .expect("the text loads")
}

fn subject(definition: &BackendDefinition, term: &str) -> Pattern {
    Pattern {
        term: internal_term(definition, term),
        constraints: Vec::new(),
    }
}

const ZERO: &str = r#"a{}(\dv{SortInt{}}("0"))"#;
const TWO: &str = r#"a{}(\dv{SortInt{}}("2"))"#;
const FIVE: &str = r#"a{}(\dv{SortInt{}}("5"))"#;

/// How a leaf halted, as far as these tests tell them apart.
#[derive(Debug, Eq, PartialEq)]
enum Halt {
    /// An undefined step (`HaltReason::Trivial`), naming its rule.
    Undefined(Option<String>),
    /// The open point of a parameter, taking no reading of it.
    Open(OpenPoint),
    /// Any other halt (the depth bound, a stuck state).
    Other,
}

/// A leaf as these tests read it: its term as the internal term prints, its readings as
/// (parameter, reading), and how it halted.
type Leaf = (String, Vec<(&'static str, &'static str)>, Halt);

/// The run from `term` in `mode`, `depth` steps deep, leaf by leaf.
fn run(definition: &BackendDefinition, term: &str, depth: u64, mode: ReadingMode) -> Vec<Leaf> {
    let result = crate::support::execute_checking_explore(
        definition,
        subject(definition, term),
        ExecutionOptions {
            max_depth: depth,
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    );
    result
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
                    HaltReason::Trivial { rule_id, .. } => Halt::Undefined(rule_id.clone()),
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint { point, .. }) => {
                        Halt::Open(*point)
                    }
                    _ => Halt::Other,
                },
            )
        })
        .collect()
}

fn printed(definition: &BackendDefinition, term: &str) -> String {
    format!("{:?}", internal_term(definition, term))
}

const APPLIED_BLOCKS: (&str, &str) = ("rule-blocks-with-undefined-result", "applied-blocks");

/// t03 at `a(0)`: strict mode stops at the step, at `a(0)`, naming the parameter and taking no
/// reading; default mode takes `applied-blocks`, so `a(0)` has no successor (the first rule's
/// undefined step), and the leaf records the reading. At `a(2)` the first rule's result has a
/// value, both readings give `b(5)`, and neither mode takes a reading.
#[test]
fn an_undefined_result_beside_a_rule_that_may_apply_is_the_parameters_open_point() {
    let definition = load(&[DIVIDES, FALLBACK]);
    let zero = printed(&definition, ZERO);
    assert_eq!(
        run(&definition, ZERO, 1, ReadingMode::Strict),
        [(
            zero.clone(),
            vec![],
            Halt::Open(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT)
        )]
    );
    assert_eq!(
        run(&definition, ZERO, 1, ReadingMode::Default),
        [(
            zero,
            vec![APPLIED_BLOCKS],
            Halt::Undefined(Some("divides".to_owned()))
        )]
    );
    let five = printed(&definition, r#"b{}(\dv{SortInt{}}("5"))"#);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            run(&definition, TWO, 1, mode),
            [(five.clone(), vec![], Halt::Other)],
            "{mode:?}"
        );
    }
}

/// t03 at `a(0)` under an Explore assignment: with no reading assigned the step stops as in
/// strict mode and the run needs the parameter; with `applied-blocks` assigned it runs as
/// default mode does, recording the reading; with `undefined-rhs-does-not-block` assigned,
/// whose step krust does not compute, the run records a gap and the step stops at the point,
/// taking no reading, which holds whatever the reading.
#[test]
fn an_explore_run_reads_rule_blocks_with_undefined_result_or_records_a_gap() {
    use k_rust_backend::open_point::GapCause;
    let definition = load(&[DIVIDES, FALLBACK]);
    let point = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
    let explored = |assignment: &[(&str, &str)]| {
        let (result, needed, gaps) = crate::support::execute_explored(
            &definition,
            subject(&definition, ZERO),
            ExecutionOptions {
                max_depth: 1,
                ..ExecutionOptions::default()
            },
            assignment,
        );
        let leaves = result
            .leaves
            .iter()
            .map(|leaf| {
                (
                    leaf.readings()
                        .iter()
                        .map(|reading| (reading.parameter, reading.reading))
                        .collect::<Vec<_>>(),
                    match &leaf.halt_reason {
                        HaltReason::Trivial { rule_id, .. } => Halt::Undefined(rule_id.clone()),
                        HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                            point, ..
                        }) => Halt::Open(*point),
                        _ => Halt::Other,
                    },
                )
            })
            .collect::<Vec<_>>();
        let gaps = gaps
            .iter()
            .map(|gap| (gap.point, gap.reading, gap.cause))
            .collect::<Vec<_>>();
        (leaves, needed, gaps)
    };
    assert_eq!(
        explored(&[]),
        (vec![(vec![], Halt::Open(point))], Some(point), vec![])
    );
    assert_eq!(
        explored(&[APPLIED_BLOCKS]),
        (
            vec![(
                vec![APPLIED_BLOCKS],
                Halt::Undefined(Some("divides".to_owned()))
            )],
            None,
            vec![]
        )
    );
    assert_eq!(
        explored(&[(APPLIED_BLOCKS.0, "undefined-rhs-does-not-block")]),
        (
            vec![(vec![], Halt::Open(point))],
            None,
            vec![(point, "undefined-rhs-does-not-block", GapCause::NotComputed)]
        )
    );
}

/// Where no rule of a larger number may apply at the undefined step's instances, both readings
/// give `a(0)` no successor: neither mode stops or takes a reading. The only such rule matches
/// `a(1)`, which the probe of the variable-free `a(0)` refutes; or it matches `d(_)`, stored
/// under another root; or there is none.
#[test]
fn an_undefined_result_no_other_rule_may_follow_takes_no_reading() {
    for rules in [
        &[DIVIDES, AT_ONE_LATER][..],
        &[DIVIDES, ELSEWHERE][..],
        &[DIVIDES][..],
    ] {
        let definition = load(rules);
        let zero = printed(&definition, ZERO);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                run(&definition, ZERO, 1, mode),
                [(
                    zero.clone(),
                    vec![],
                    Halt::Undefined(Some("divides".to_owned()))
                )],
                "{rules:?} {mode:?}"
            );
        }
    }
}

/// A result emptied by the `ensures` alone, its right side `b(X)` having a value, blocks the
/// rule of the larger number under both readings (t03's [ruling.kore], its last case): `a(0)`
/// has no successor in either mode and no reading is taken.
#[test]
fn a_result_the_ensures_alone_empties_blocks_under_both_readings() {
    let definition = load(&[ENSURES_ONE, FALLBACK]);
    let zero = printed(&definition, ZERO);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            run(&definition, ZERO, 1, mode),
            [(
                zero.clone(),
                vec![],
                Halt::Undefined(Some("ensures-one".to_owned()))
            )],
            "{mode:?}"
        );
    }
}

/// A bare step opens no reading scope and answers the open point, by the all-path and the
/// sequential step alike; inside a default-mode scope each takes `applied-blocks`, which the
/// scope records, and gives the undefined step, whose entry records it too.
#[test]
fn both_steps_answer_the_open_point_without_a_default_scope() {
    let definition = load(&[DIVIDES, FALLBACK]);
    let zero = subject(&definition, ZERO);
    let open = |result: RewriteResult| match result {
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::OpenPoint { rule_id, point },
            pattern,
        } => {
            assert_eq!(pattern, zero);
            (rule_id, point)
        }
        other => panic!("unexpected step: {other:#?}"),
    };
    let expected = (
        "divides".to_owned(),
        OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
    );
    assert_eq!(
        open(rewrite_step(&definition, &zero, &mut FreshCounter::default()).expect("not stopped")),
        expected
    );
    assert_eq!(
        open(
            rewrite_step_sequential_with_solver(
                &definition,
                &zero,
                &mut FreshCounter::default(),
                &NoSolver
            )
            .expect("not stopped")
        ),
        expected
    );
    let reading = ParameterReading {
        parameter: APPLIED_BLOCKS.0,
        reading: APPLIED_BLOCKS.1,
    };
    let undefined = |result: RewriteResult| match result {
        RewriteResult::Trivial(pattern, entries) => {
            assert_eq!(pattern, zero);
            assert!(
                entries.iter().all(|entry| entry
                    .diagnostics
                    .contains(&BackendDiagnostic::ParameterReading(reading))),
                "{entries:#?}"
            );
        }
        other => panic!("unexpected step: {other:#?}"),
    };
    let scope = ReadingScope::enter(ReadingMode::Default);
    undefined(rewrite_step(&definition, &zero, &mut FreshCounter::default()).expect("not stopped"));
    undefined(
        rewrite_step_sequential_with_solver(
            &definition,
            &zero,
            &mut FreshCounter::default(),
            &NoSolver,
        )
        .expect("not stopped"),
    );
    assert_eq!(scope.readings(), [reading]);
}

/// A candidate whose right side the step shows defined under `td`'s `total` claim, and whose
/// successor only its normalization finds `\bottom`, is no dependence on the parameter: under the
/// claim the right side has a value, so the rule applies under both readings, and where the
/// normalization contradicts the claim the run records the contradiction. The all-path run, and
/// the sequential one (no later rule of priority 40 stands in for it), end at the undefined step
/// in both modes, taking no reading.
#[test]
fn a_right_side_a_trusted_claim_shows_defined_is_no_dependence() {
    let mut rules = TOTAL_TD.to_vec();
    rules.extend([TRUSTED, FALLBACK]);
    let definition = load(&rules);
    let zero = subject(&definition, ZERO);
    for execution_mode in [ExecutionMode::All, ExecutionMode::Any] {
        for reading_mode in [ReadingMode::Default, ReadingMode::Strict] {
            let result = execute(
                &definition,
                zero.clone(),
                ExecutionOptions {
                    max_depth: 1,
                    mode: execution_mode,
                    reading_mode,
                    ..ExecutionOptions::default()
                },
            );
            let context = format!("{execution_mode:?} {reading_mode:?}: {result:#?}");
            let [leaf] = result.leaves.as_slice() else {
                panic!("one leaf: {context}");
            };
            assert!(
                matches!(
                    &leaf.halt_reason,
                    HaltReason::Trivial {
                        rule_id: Some(rule),
                        contradicted_total: Some(_),
                        ..
                    } if rule == "trusted"
                ),
                "{context}"
            );
            assert_eq!(leaf.readings(), [], "{context}");
            assert!(!result.contradicted_claims.is_empty(), "{context}");
        }
    }
}

/// A candidate whose right side the step shows defined under `g`'s ceil lemma, and whose
/// successor only its normalization finds `\bottom`, is no dependence on the parameter either:
/// under the lemma the right side has a value, so the rule applies under both readings, in
/// strict mode too, which neither stops at the open point nor takes a reading. The normalization
/// contradicts the lemma at `g(0)`, and the run records that contradiction, naming the lemma, on
/// the result's list and on the `Trivial` leaf whose halt rests on it, observed by the rule whose
/// successor it normalized. `contradictedTotal`, which names a `total` claim, stays absent.
#[test]
fn a_right_side_a_contradicted_ceil_lemma_shows_defined_records_the_lemma() {
    let mut rules = CEIL_G.to_vec();
    rules.extend([TRUSTED_CEIL, FALLBACK]);
    records_the_lemma(
        &rules,
        ZERO,
        "trusted-ceil",
        "ceil-g",
        r#"g{}(\dv{SortInt{}}("0"))"#,
    );
}

/// A ceil lemma whose condition is `\top` at the instance only once simplified,
/// `\ceil(g2(X)) = (X =/=Int 5)`, is false at `g2(0)`, which `g2`'s equation makes `\bottom`. The
/// load cannot show `b(g2(X))` defined by it (the condition is open there), and the step, deciding
/// its obligation at `a(0)`, finds the right side undefined itself: the parameter's open point,
/// as for a right side with no lemma (strict mode stops there, default mode takes
/// `applied-blocks` and gives the undefined step). The evaluation of `g2(0)` contradicts the
/// lemma as the analysis reads it, and the run records that, ground, in both modes.
#[test]
fn a_right_side_a_contradicted_guarded_ceil_lemma_shows_defined_records_the_lemma() {
    let mut rules = CEIL_G_GUARDED.to_vec();
    rules.extend([TRUSTED_GUARDED_CEIL, FALLBACK]);
    records_the_lemma_at_the_open_point(
        &rules,
        ZERO,
        "trusted-guarded-ceil",
        "ceil-g2",
        r#"g2{}(\dv{SortInt{}}("0"))"#,
    );
}

/// The run from `from` over `rules`, in every execution and reading mode, whose step finds its
/// right side undefined itself: one leaf at `from`, the parameter's open point in strict mode,
/// and in default mode `rule`'s undefined step under `applied-blocks`; in both, the result's list
/// carries the ground record of the ceil equation `lemma` at `application`, observed by `rule`.
fn records_the_lemma_at_the_open_point(
    rules: &[&str],
    from: &str,
    rule_label: &str,
    lemma: &str,
    application: &str,
) {
    let definition = load(rules);
    let application = internal_term(&definition, application);
    let zero = printed(&definition, from);
    for execution_mode in [ExecutionMode::All, ExecutionMode::Any] {
        for reading_mode in [ReadingMode::Default, ReadingMode::Strict] {
            let result = execute(
                &definition,
                subject(&definition, from),
                ExecutionOptions {
                    max_depth: 1,
                    mode: execution_mode,
                    reading_mode,
                    ..ExecutionOptions::default()
                },
            );
            let context = format!("{execution_mode:?} {reading_mode:?}: {result:#?}");
            let [leaf] = result.leaves.as_slice() else {
                panic!("one leaf: {context}");
            };
            assert_eq!(format!("{:?}", leaf.pattern.term), zero, "{context}");
            match reading_mode {
                ReadingMode::Strict => {
                    assert!(
                        matches!(
                            &leaf.halt_reason,
                            HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                                point,
                                ..
                            }) if *point == OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
                        ),
                        "{context}"
                    );
                    assert_eq!(leaf.readings(), [], "{context}");
                }
                _ => {
                    assert!(
                        matches!(
                            &leaf.halt_reason,
                            HaltReason::Trivial { rule_id: Some(rule), .. }
                                if rule == rule_label
                        ),
                        "{context}"
                    );
                    assert_eq!(
                        leaf.readings()
                            .iter()
                            .map(|reading| (reading.parameter, reading.reading))
                            .collect::<Vec<_>>(),
                        [APPLIED_BLOCKS],
                        "{context}"
                    );
                }
            }
            assert!(
                result.contradicted_claims.iter().any(|claim| {
                    claim.ceil_equation().is_some_and(|ceil| {
                        ceil.label.as_deref() == Some(lemma) && ceil.application == application
                    }) && claim
                        .rule
                        .as_ref()
                        .is_some_and(|rule| rule.label.as_deref() == Some(rule_label))
                        && claim.ground
                }),
                "{context}"
            );
        }
    }
}

/// The run from `from` over `rules`, in every execution and reading mode: one `Trivial` leaf of
/// `rule`, without `contradictedTotal` and taking no reading, which with the result's list
/// carries the ground record of the ceil equation `lemma` at `application`, observed by `rule`;
/// and, with the claim checks off, the same leaf and no record.
fn records_the_lemma(rules: &[&str], from: &str, rule_label: &str, lemma: &str, application: &str) {
    let definition = load(rules);
    let zero = subject(&definition, from);
    let application = internal_term(&definition, application);
    let names_the_lemma = |claim: &k_rust_backend::path_facts::ContradictedClaim| {
        claim.ceil_equation().is_some_and(|ceil| {
            ceil.label.as_deref() == Some(lemma) && ceil.application == application
        }) && claim
            .rule
            .as_ref()
            .is_some_and(|rule| rule.label.as_deref() == Some(rule_label))
            && claim.ground
    };
    for execution_mode in [ExecutionMode::All, ExecutionMode::Any] {
        for reading_mode in [ReadingMode::Default, ReadingMode::Strict] {
            let options = ExecutionOptions {
                max_depth: 1,
                mode: execution_mode,
                reading_mode,
                ..ExecutionOptions::default()
            };
            let result = execute(&definition, zero.clone(), options.clone());
            let context = format!("{execution_mode:?} {reading_mode:?}: {result:#?}");
            let [leaf] = result.leaves.as_slice() else {
                panic!("one leaf: {context}");
            };
            assert!(
                matches!(
                    &leaf.halt_reason,
                    HaltReason::Trivial {
                        rule_id: Some(rule),
                        contradicted_total: None,
                        ..
                    } if rule == rule_label
                ),
                "{context}"
            );
            // The check observes and decides nothing: without it the run is the same, with no
            // record.
            let unchecked = k_rust_backend::path_facts::without_claim_checks(|| {
                execute(&definition, zero.clone(), options)
            });
            let [unchecked_leaf] = unchecked.leaves.as_slice() else {
                panic!("one leaf without the check: {unchecked:#?}");
            };
            assert_eq!(
                format!(
                    "{:?}",
                    (&unchecked_leaf.pattern, &unchecked_leaf.halt_reason)
                ),
                format!("{:?}", (&leaf.pattern, &leaf.halt_reason)),
                "{context}"
            );
            assert!(unchecked.contradicted_claims.is_empty(), "{unchecked:#?}");
            assert_eq!(leaf.readings(), [], "{context}");
            assert!(
                result.contradicted_claims.iter().any(names_the_lemma),
                "{context}"
            );
            assert!(
                leaf.diagnostics.iter().any(|diagnostic| matches!(
                    diagnostic,
                    BackendDiagnostic::ContradictedClaim(claim) if names_the_lemma(claim)
                )),
                "{context}"
            );
        }
    }
}

/// A ceil lemma that holds records nothing: `h(0)` is `1`, so `a(0)` steps to `b(1)` in every
/// mode, and the run records no contradicted claim.
#[test]
fn a_right_side_a_true_ceil_lemma_shows_defined_records_nothing() {
    let mut rules = CEIL_H.to_vec();
    rules.extend([TRUSTED_TRUE_CEIL, FALLBACK]);
    let definition = load(&rules);
    let one = printed(&definition, r#"b{}(\dv{SortInt{}}("1"))"#);
    for execution_mode in [ExecutionMode::All, ExecutionMode::Any] {
        for reading_mode in [ReadingMode::Default, ReadingMode::Strict] {
            let result = execute(
                &definition,
                subject(&definition, ZERO),
                ExecutionOptions {
                    max_depth: 1,
                    mode: execution_mode,
                    reading_mode,
                    ..ExecutionOptions::default()
                },
            );
            let context = format!("{execution_mode:?} {reading_mode:?}: {result:#?}");
            let [leaf] = result.leaves.as_slice() else {
                panic!("one leaf: {context}");
            };
            assert_eq!(format!("{:?}", leaf.pattern.term), one, "{context}");
            assert!(result.contradicted_claims.is_empty(), "{context}");
        }
    }
}

/// A ceil lemma refuted by a builtin alone: at `a(5)` the step's obligation evaluates
/// `b(lh(5))`, whose equation gives `5 %Int 0`, which no equation rewrites and whose hook gives
/// no value: the right side is undefined, the parameter's open point. A hook's semantics are
/// axioms of the definition as its equations are, so `5 %Int 0` is `\bottom` and the lemma
/// `\ceil(I1 %Int I2) = \top`, which states it defined, is contradicted there: the run records
/// that, ground, in both modes.
#[test]
fn a_ceil_lemma_a_builtin_refutes_records_the_lemma() {
    let mut rules = CEIL_MOD.to_vec();
    rules.extend(LH_MOD_ZERO);
    rules.extend([TRUSTED_MOD, FALLBACK]);
    records_the_lemma_at_the_open_point(
        &rules,
        FIVE,
        "trusted-mod",
        "ceil-mod",
        r#"modInt{}(\dv{SortInt{}}("5"), \dv{SortInt{}}("0"))"#,
    );
}

/// The same with `/Int`: `\ceil(I1 /Int I2) = \top` is contradicted at `5 /Int 0`, which
/// `INT.tdiv` gives no value.
#[test]
fn a_ceil_lemma_a_division_refutes_records_the_lemma() {
    let mut rules = CEIL_DIV_TOP.to_vec();
    rules.extend([TRUSTED_DIV, FALLBACK]);
    records_the_lemma_at_the_open_point(
        &rules,
        FIVE,
        "trusted-div",
        "ceil-div-top",
        r#"divInt{}(\dv{SortInt{}}("5"), \dv{SortInt{}}("0"))"#,
    );
}

/// A right side the load shows defined by a ceil lemma a builtin refutes: `\ceil(I1 %Int I2) =
/// \top` shows `b(X %Int 0)` defined, so `a(5)` steps under both readings without the open point,
/// and only the successor's normalization finds `5 %Int 0` `\bottom`, by the hook: the run
/// records the lemma contradicted there, as for a lemma an equation refutes.
#[test]
fn a_right_side_a_ceil_lemma_a_builtin_refutes_shows_defined_records_the_lemma() {
    let mut rules = CEIL_MOD.to_vec();
    rules.extend([TRUSTED_MOD_ZERO, FALLBACK]);
    records_the_lemma(
        &rules,
        FIVE,
        "trusted-mod-zero",
        "ceil-mod",
        r#"modInt{}(\dv{SortInt{}}("5"), \dv{SortInt{}}("0"))"#,
    );
}

/// A ceil lemma a builtin does not refute records nothing: `lh(5)` is `5 %Int 2`, which the hook
/// gives the value `1`, so `a(5)` steps to `b(1)` in every mode, and the run records no
/// contradicted claim.
#[test]
fn a_ceil_lemma_a_builtin_upholds_records_nothing() {
    let mut rules = CEIL_MOD.to_vec();
    rules.extend(LH_MOD_TWO);
    rules.extend([TRUSTED_MOD, FALLBACK]);
    let definition = load(&rules);
    let one = printed(&definition, r#"b{}(\dv{SortInt{}}("1"))"#);
    for execution_mode in [ExecutionMode::All, ExecutionMode::Any] {
        for reading_mode in [ReadingMode::Default, ReadingMode::Strict] {
            let result = execute(
                &definition,
                subject(&definition, FIVE),
                ExecutionOptions {
                    max_depth: 1,
                    mode: execution_mode,
                    reading_mode,
                    ..ExecutionOptions::default()
                },
            );
            let context = format!("{execution_mode:?} {reading_mode:?}: {result:#?}");
            let [leaf] = result.leaves.as_slice() else {
                panic!("one leaf: {context}");
            };
            assert_eq!(format!("{:?}", leaf.pattern.term), one, "{context}");
            assert!(result.contradicted_claims.is_empty(), "{context}");
        }
    }
}

/// The steps from a symbolic `a(Y)`, which ask Z3.
#[cfg(feature = "z3")]
mod symbolic {
    use super::*;
    use k_rust_backend::rewrite::{UndecidedStep, rewrite_step_with_solver};
    use k_rust_backend::smt::Z3Solver;

    /// The symbolic step without a default scope: `Ok` the number of candidates where it takes
    /// no reading, `Err` the open point it answers.
    fn symbolic_step(rules: &[&str]) -> Result<usize, OpenPoint> {
        let definition = load(rules);
        let symbolic = subject(&definition, "a{}(Y:SortInt{})");
        let solver = Z3Solver::new(&definition).expect("Z3 starts");
        match rewrite_step_with_solver(
            &definition,
            &symbolic,
            &mut FreshCounter::default(),
            &solver,
        )
        .expect("not stopped")
        {
            RewriteResult::Indeterminate {
                reason: IndeterminateReason::OpenPoint { point, .. },
                ..
            } => Err(point),
            RewriteResult::Branch { branches, .. } => Ok(branches.len()),
            RewriteResult::Finished(_) => Ok(1),
            other => panic!("unexpected step: {other:#?}"),
        }
    }

    /// A subject with variables is not probed: under the undefined sub-case's condition it may
    /// simplify to a term the probe did not read, so a rule of a larger number its rule index
    /// holds counts as one that may apply unless its left-hand side clashes with the subject at a
    /// constructor or a literal. On `a(Y)` the index holds none beside `divides` alone, nor
    /// beside `d(X) => c(X)`, which is stored under another root; then the undefined sub-case at
    /// `Y = 0` has no successor under both readings and the step takes none. Beside the fallback
    /// it answers the open point, and beside `a(1) => c(1)` too, whose literal meets the
    /// subject's variable `Y`, though that rule applies at no instance of the sub-case (`Y = 0`):
    /// the over-approximation, which only stops more often.
    #[test]
    fn a_symbolic_step_depends_where_its_index_holds_a_larger_number() {
        assert_eq!(symbolic_step(&[DIVIDES]), Ok(1));
        assert_eq!(symbolic_step(&[DIVIDES, ELSEWHERE]), Ok(1));
        for later in [FALLBACK, AT_ONE_LATER] {
            assert_eq!(
                symbolic_step(&[DIVIDES, later]),
                Err(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT),
                "{later}"
            );
        }
    }

    /// On a symbolic `a(Y)` the first rule gives `b(10 /Int Y)` where `Y =/= 0` and has an undefined
    /// sub-case at `Y = 0`, where the fallback may apply: without a default scope the step answers
    /// the open point; in one, it branches on `applied-blocks` and each candidate records it.
    #[test]
    fn a_branching_step_with_an_undefined_sub_case_depends_on_the_parameter() {
        let definition = load(&[DIVIDES, FALLBACK]);
        let symbolic = subject(&definition, "a{}(Y:SortInt{})");
        let solver = Z3Solver::new(&definition).expect("Z3 starts");
        let step = || {
            rewrite_step_with_solver(
                &definition,
                &symbolic,
                &mut FreshCounter::default(),
                &solver,
            )
            .expect("not stopped")
        };
        assert!(
            matches!(
                step(),
                RewriteResult::Indeterminate {
                    reason: IndeterminateReason::OpenPoint { point, .. },
                    ..
                } if point == OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
            ),
            "{:#?}",
            step()
        );
        let reading = BackendDiagnostic::ParameterReading(ParameterReading {
            parameter: APPLIED_BLOCKS.0,
            reading: APPLIED_BLOCKS.1,
        });
        let _scope = ReadingScope::enter(ReadingMode::Default);
        match step() {
            RewriteResult::Branch {
                branches, trivial, ..
            } => {
                assert_eq!(branches.len(), 1, "{branches:#?}");
                assert!(!trivial.is_empty());
                assert!(
                    branches
                        .iter()
                        .all(|branch| branch.diagnostics.contains(&reading))
                );
            }
            other => panic!("unexpected step: {other:#?}"),
        }
    }

    /// The undefined sub-case of a lower group: on `a(Y)`, `a(1) => d(1)` takes `Y = 1`, and the
    /// first rule applies to the remainder `Y =/= 1`, with an undefined sub-case at `Y = 0` where the
    /// fallback may apply. Without a default scope the remainder is left at the open point, beside
    /// the higher group's candidate; in one, the step takes `applied-blocks` and the remainder is
    /// rewritten as that reading gives.
    #[test]
    fn a_lower_groups_undefined_sub_case_leaves_the_remainder_open() {
        let definition = load(&[AT_ONE, DIVIDES, FALLBACK]);
        let symbolic = subject(&definition, "a{}(Y:SortInt{})");
        let solver = Z3Solver::new(&definition).expect("Z3 starts");
        let step = || {
            rewrite_step_with_solver(
                &definition,
                &symbolic,
                &mut FreshCounter::default(),
                &solver,
            )
            .expect("not stopped")
        };
        match step() {
            RewriteResult::Branch {
                branches,
                remainder: Some(remainder),
                ..
            } => {
                assert_eq!(branches.len(), 1, "{branches:#?}");
                assert_eq!(branches[0].label.as_deref(), Some("at-one"));
                assert!(
                    matches!(
                        &remainder.indeterminate,
                        Some(UndecidedStep::Indeterminate(IndeterminateReason::OpenPoint {
                            rule_id,
                            point,
                        })) if rule_id == "divides"
                            && *point == OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
                    ),
                    "{remainder:#?}"
                );
            }
            other => panic!("unexpected step: {other:#?}"),
        }
        let scope = ReadingScope::enter(ReadingMode::Default);
        match step() {
            RewriteResult::Branch {
                branches,
                remainder,
                trivial,
                ..
            } => {
                let mut labels = branches
                    .iter()
                    .map(|branch| branch.label.as_deref())
                    .collect::<Vec<_>>();
                labels.sort();
                assert_eq!(labels, [Some("at-one"), Some("divides")], "{branches:#?}");
                assert!(remainder.is_none(), "{remainder:#?}");
                assert!(!trivial.is_empty());
            }
            other => panic!("unexpected step: {other:#?}"),
        }
        assert_eq!(
            scope.readings(),
            [ParameterReading {
                parameter: APPLIED_BLOCKS.0,
                reading: APPLIED_BLOCKS.1,
            }]
        );
    }

    /// `q`, a constructor of `Cmd` over two `Cmd`s.
    const PAIR: &str =
        r#"symbol q{}(SortCmd{}, SortCmd{}) : SortCmd{} [constructor{}(), functional{}()]"#;

    /// `q(a(X), C) => b(10 /Int X)` at priority 40, whose right side has no value at `X = 0`.
    const PAIR_DIVIDES: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), q{}(a{}(X:SortInt{}), C:SortCmd{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{})))) [priority{}("40"), label{}("pair-divides")]"#;

    /// `q(d(X), C) => c(X)`, at the unstated 50: stored under the root `q` with `pair-divides`,
    /// its first argument's root `d` clashes with `a`.
    const PAIR_CLASH: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), q{}(d{}(X:SortInt{}), C:SortCmd{})), \and{SortCmd{}}(\top{SortCmd{}}(), c{}(X:SortInt{})))  [label{}("pair-clash")]"#;

    /// `q(a(X), d(W)) => c(X)`, at the unstated 50: its second argument `d(W)` is a constructor
    /// application where the subject below has a variable.
    const PAIR_MAY: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), q{}(a{}(X:SortInt{}), d{}(W:SortInt{}))), \and{SortCmd{}}(\top{SortCmd{}}(), c{}(X:SortInt{})))  [label{}("pair-may")]"#;

    /// The step from the symbolic `q(a(Y), Z)` in a `mode` scope: `Ok` the number of candidates
    /// where it takes no open point, `Err` the open point it answers; and the readings the scope
    /// records.
    fn pair_step(
        sibling: &str,
        mode: ReadingMode,
    ) -> (Result<usize, OpenPoint>, Vec<ParameterReading>) {
        let definition = load(&[PAIR, PAIR_DIVIDES, sibling]);
        let symbolic = subject(&definition, "q{}(a{}(Y:SortInt{}), Z:SortCmd{})");
        let solver = Z3Solver::new(&definition).expect("Z3 starts");
        let scope = ReadingScope::enter(mode);
        let step = match rewrite_step_with_solver(
            &definition,
            &symbolic,
            &mut FreshCounter::default(),
            &solver,
        )
        .expect("not stopped")
        {
            RewriteResult::Indeterminate {
                reason: IndeterminateReason::OpenPoint { point, .. },
                ..
            } => Err(point),
            RewriteResult::Branch { branches, .. } => Ok(branches.len()),
            RewriteResult::Finished(_) => Ok(1),
            other => panic!("unexpected step: {other:#?}"),
        };
        (step, scope.readings().to_vec())
    }

    /// On the symbolic `q(a(Y), Z)` the first rule gives `b(10 /Int Y)` where `Y =/= 0` and
    /// leaves an undefined sub-case at `Y = 0`. `q(d(X), C) => c(X)` clashes with the subject at
    /// `a` against `d`, two symbols declared `constructor`, which no instance of `Y` or `Z` and
    /// no simplification of the subject changes: it applies at no instance, both readings give
    /// the sub-case no successor, and the step takes no reading in either mode. `q(a(X), d(W))`
    /// meets the subject's variable `Z` with `d(W)`, so it may apply at an instance of the
    /// sub-case: strict mode answers the open point and default mode records `applied-blocks`.
    #[test]
    fn a_symbolic_sibling_clashing_at_a_constructor_takes_no_reading() {
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(pair_step(PAIR_CLASH, mode), (Ok(1), vec![]), "{mode:?}");
        }
        assert_eq!(
            pair_step(PAIR_MAY, ReadingMode::Strict),
            (Err(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT), vec![])
        );
        assert_eq!(
            pair_step(PAIR_MAY, ReadingMode::Default),
            (
                Ok(1),
                vec![ParameterReading {
                    parameter: APPLIED_BLOCKS.0,
                    reading: APPLIED_BLOCKS.1,
                }]
            )
        );
    }

    /// `e`, a constructor of `Cmd` over a `Key`.
    const KEYED: &str = r#"symbol e{}(SortKey{}) : SortCmd{} [constructor{}(), functional{}()]"#;

    /// `q(a(X), e("u")) => c(X)`, at the unstated 50: it meets the subject `q(a(Y), e("v"))`
    /// at two constructor applications of one symbol, and differs from it only at the two
    /// `Key` literals `"u"` and `"v"`.
    const PAIR_KEY_U: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), q{}(a{}(X:SortInt{}), e{}(\dv{SortKey{}}("u")))), \and{SortCmd{}}(\top{SortCmd{}}(), c{}(X:SortInt{})))  [label{}("pair-key-u")]"#;

    /// The step from the symbolic `q(a(Y), e("v"))` beside `pair-divides` and `pair-key-u`, with
    /// `SortKey` declared by `key_sort`, in a `mode` scope, as [`pair_step`] reads it.
    fn keyed_step(
        key_sort: &str,
        mode: ReadingMode,
    ) -> (Result<usize, OpenPoint>, Vec<ParameterReading>) {
        let definition = load(&[key_sort, KEYED, PAIR, PAIR_DIVIDES, PAIR_KEY_U]);
        let symbolic = subject(
            &definition,
            r#"q{}(a{}(Y:SortInt{}), e{}(\dv{SortKey{}}("v")))"#,
        );
        let solver = Z3Solver::new(&definition).expect("Z3 starts");
        let scope = ReadingScope::enter(mode);
        let step = match rewrite_step_with_solver(
            &definition,
            &symbolic,
            &mut FreshCounter::default(),
            &solver,
        )
        .expect("not stopped")
        {
            RewriteResult::Indeterminate {
                reason: IndeterminateReason::OpenPoint { point, .. },
                ..
            } => Err(point),
            RewriteResult::Branch { branches, .. } => Ok(branches.len()),
            RewriteResult::Finished(_) => Ok(1),
            other => panic!("unexpected step: {other:#?}"),
        };
        (step, scope.readings().to_vec())
    }

    /// On the symbolic `q(a(Y), e("v"))` the first rule leaves an undefined sub-case at `Y = 0`,
    /// and `q(a(X), e("u"))` meets the subject only at the literals `"u"` and `"v"`. At a `Key`
    /// declared with `hasDomainValues` and no hook, that the two are apart is sentence (a) of
    /// `hookless-token-literal`: a default-mode step takes `distinct-elements`, records it, and
    /// finds that the rule applies at no instance, so both readings of
    /// `rule-blocks-with-undefined-result` give the sub-case no successor and it takes none. A
    /// strict step takes no reading of the literals, so the rule may apply there, and the step
    /// answers the open point of `rule-blocks-with-undefined-result` rather than decide the
    /// literals apart. The contrast differs only in the sort's hook: at a `Key` hooked
    /// `STRING.String` the two texts are distinct strings, the rule clashes in both modes, and the
    /// step takes no reading.
    #[test]
    fn a_symbolic_sibling_clashing_at_hookless_literals_clashes_only_where_the_point_is_read() {
        const HOOKLESS_KEY: &str = r#"sort SortKey{} [hasDomainValues{}()]"#;
        const HOOKED_KEY: &str =
            r#"hooked-sort SortKey{} [hook{}("STRING.String"), hasDomainValues{}()]"#;
        let distinct = ParameterReading {
            parameter: "hookless-token-literal",
            reading: "distinct-elements",
        };
        assert_eq!(
            keyed_step(HOOKLESS_KEY, ReadingMode::Default),
            (Ok(1), vec![distinct])
        );
        assert_eq!(
            keyed_step(HOOKLESS_KEY, ReadingMode::Strict),
            (Err(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT), vec![])
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(keyed_step(HOOKED_KEY, mode), (Ok(1), vec![]), "{mode:?}");
        }
    }
}
