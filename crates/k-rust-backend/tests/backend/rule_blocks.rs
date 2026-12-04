//! A rule whose left side matches and whose `requires` holds, but whose right side has no value
//! there (kk:t03-applied-rule-blocks): whether it applies, and so blocks the rules of a larger
//! priority number and keeps the configuration from being final, is the parameter
//! `rule-blocks-with-undefined-result`. Under its default, `applied-blocks`, `a(0)` has no
//! successor and is not final; under `undefined-rhs-does-not-block` it steps to `c(0)` beside a
//! rule `a(X) => c(X)` of a larger number, and with no rule of a larger number that applies it is
//! final (kk:t06-final-configuration: a final configuration is one no rule applies to). The
//! readings so differ at every such instance, whatever the larger numbers hold. A step at one
//! answers the parameter's open point in strict mode (and with no reading scope open, as a bare
//! step has), and in default mode takes `applied-blocks` and records it on what it gives. Where
//! the result is emptied by the `ensures` alone with the right side defined, the rule applies
//! under both readings, and the step takes no reading in either mode.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::diagnostic::BackendDiagnostic;
use k_rust_backend::fresh::FreshCounter;
use k_rust_backend::open_point::{
    OpenPoint, OpenPoints, ParameterReading, ReadingMode, ReadingScope,
};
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
/// claim `\ceil(g(X)) = \top` (`simplification`), which states every application of `g`
/// defined: the claim is contradicted at `g(0)`, where `g`'s own equation gives `\bottom`. At the
/// unhooked `g` it is withheld (kk:t217-simp-ens): no step applies it.
const CEIL_G: [&str; 3] = [
    r#"symbol g{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(g{}(X0:SortInt{}), \and{SortInt{}}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{}), \top{SortInt{}}()))) [label{}("g")]"#,
    r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(g{}(X:SortInt{})), \and{R}(\top{R}(), \top{R}()))) [label{}("ceil-g"), simplification{}()]"#,
];

/// [`CEIL_G`] with the same ceil sentence written as an axiom (no `simplification`): a sentence
/// of the theory, which a step applies, and which `g`'s equation contradicts at `g(0)`.
const CEIL_G_AXIOM: [&str; 3] = [
    r#"symbol g{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(g{}(X0:SortInt{}), \and{SortInt{}}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{}), \top{SortInt{}}()))) [label{}("g")]"#,
    r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(g{}(X:SortInt{})), \and{R}(\top{R}(), \top{R}()))) [label{}("ceil-g")]"#,
];

/// `a(X) => b(g(X))` at priority 40: beside the ceil axiom of `g`, the step applies it, so it
/// shows the right side defined without deciding an obligation, and only the successor's
/// normalization finds it `\bottom` at `X = 0`.
const TRUSTED_CEIL: &str = r#"axiom{} \rewrites{SortCmd{}}(\and{SortCmd{}}(\top{SortCmd{}}(), a{}(X:SortInt{})), \and{SortCmd{}}(\top{SortCmd{}}(), b{}(g{}(X:SortInt{})))) [priority{}("40"), label{}("trusted-ceil")]"#;

/// `g2`, partial, whose one equation `g2(X) = 10 /Int X` has no value at `X = 0`, and the ceil
/// claim `\ceil(g2(X)) = (X =/=Int 5)` (`simplification`), which states `g2(0)` defined once its
/// condition is simplified: the claim is contradicted at `g2(0)`. At the unhooked `g2` it is
/// withheld (kk:t217-simp-ens): no step applies it.
const CEIL_G_GUARDED: [&str; 3] = [
    r#"symbol g2{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(g2{}(X0:SortInt{}), \and{SortInt{}}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{}), \top{SortInt{}}()))) [label{}("g2")]"#,
    r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(g2{}(X:SortInt{})), \and{R}(\equals{SortBool{}, R}(neInt{}(X:SortInt{}, \dv{SortInt{}}("5")), \dv{SortBool{}}("true")), \top{R}()))) [label{}("ceil-g2"), simplification{}()]"#,
];

/// [`CEIL_G_GUARDED`] with the same ceil sentence written as an axiom (no `simplification`): a
/// sentence of the theory, which `g2`'s equation contradicts at `g2(0)`.
const CEIL_G_GUARDED_AXIOM: [&str; 3] = [
    r#"symbol g2{}(SortInt{}) : SortInt{} [function{}()]"#,
    r#"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())), \equals{SortInt{}, R}(g2{}(X0:SortInt{}), \and{SortInt{}}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{}), \top{SortInt{}}()))) [label{}("g2")]"#,
    r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(g2{}(X:SortInt{})), \and{R}(\equals{SortBool{}, R}(neInt{}(X:SortInt{}, \dv{SortInt{}}("5")), \dv{SortBool{}}("true")), \top{R}()))) [label{}("ceil-g2")]"#,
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

/// `lh(I) = I %Int 0`, and `lh(I) = I` otherwise: every right side of `lh` would be defined under
/// the lemma `ceil-mod`, which the first one's hook contradicts at every argument (the gate
/// withholds the lemma, so no step rests on it).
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

/// `a(X) => b(X %Int 0)` at priority 40, which `ceil-mod` would show defined were it applied.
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
    /// The open points of parameters, taking no reading of them.
    Open(OpenPoints),
    /// Any other halt (the depth bound, a stuck state).
    Other,
}

/// A leaf as these tests read it: its term as the internal term prints, its readings as
/// (parameter, reading), and how it halted.
type Leaf = (String, Vec<(&'static str, &'static str)>, Halt);

/// The run from `term` in `mode`, `depth` steps deep, leaf by leaf.
fn run(definition: &BackendDefinition, term: &str, depth: u64, mode: ReadingMode) -> Vec<Leaf> {
    let result = k_rust_backend::rewrite::execute_with_solver(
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
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                        points, ..
                    }) => Halt::Open(*points),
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
/// value, both readings give `b(5)`, and neither mode takes a reading of the parameter. The
/// depth-bound leaf `b(5)` is an end at the `functional{}()` constructor `b` the rule wrote, so
/// it rests on `b`'s count: a default-mode run records the pair [`END_COUNT`] there, and a strict
/// one keeps the leaf, carrying the count's open point on its depth bound ([`Halt::Other`]).
#[test]
fn an_undefined_result_beside_a_rule_that_may_apply_is_the_parameters_open_point() {
    let definition = load(&[DIVIDES, FALLBACK]);
    let zero = printed(&definition, ZERO);
    assert_eq!(
        run(&definition, ZERO, 1, ReadingMode::Strict),
        [(
            zero.clone(),
            vec![],
            Halt::Open(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT.into())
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
    assert_eq!(
        run(&definition, TWO, 1, ReadingMode::Default),
        [(five.clone(), END_COUNT.to_vec(), Halt::Other)]
    );
    assert_eq!(
        run(&definition, TWO, 1, ReadingMode::Strict),
        [(five, vec![], Halt::Other)]
    );
}

/// kk:t400-ctor-functional's `one-value` and kk:t397's `functional-axiom`, which an end records
/// where its path wrote a `functional{}()` constructor its term still holds (T400-END).
const END_COUNT: [(&str, &str); 2] = [
    ("constructor-term-value-count", "one-value"),
    ("functional-attribute-meaning", "functional-axiom"),
];

/// Where no rule of a larger number applies at the undefined step's instances, the readings still
/// differ: under `applied-blocks` `divides` applies at `a(0)`, which has no successor and is not
/// final; under `undefined-rhs-does-not-block` no rule applies to `a(0)`, which is final. So
/// strict mode stops at the parameter's open point and default mode takes `applied-blocks` and
/// records it. The only rule of a larger number matches `a(1)`, which the probe of the
/// variable-free `a(0)` refutes; or it matches `d(_)`, stored under another root; or there is
/// none.
#[test]
fn an_undefined_result_no_other_rule_may_follow_depends_on_finality() {
    for rules in [
        &[DIVIDES, AT_ONE_LATER][..],
        &[DIVIDES, ELSEWHERE][..],
        &[DIVIDES][..],
    ] {
        let definition = load(rules);
        let zero = printed(&definition, ZERO);
        assert_eq!(
            run(&definition, ZERO, 1, ReadingMode::Strict),
            [(
                zero.clone(),
                vec![],
                Halt::Open(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT.into())
            )],
            "{rules:?}"
        );
        assert_eq!(
            run(&definition, ZERO, 1, ReadingMode::Default),
            [(
                zero.clone(),
                vec![APPLIED_BLOCKS],
                Halt::Undefined(Some("divides".to_owned()))
            )],
            "{rules:?}"
        );
    }
}

/// The text of the control c75-dd-t03-applied-blocks (c12-t03-false-ensures's), whose start is
/// `d`: `f(a)` has no value, since the equation `f(a) = b ensures a = b` applies at `a` with a
/// false `ensures` and so restricts the `owise` equation `f(X) = c`; and the one rule
/// `d => f(a)` matches `d`. No rule of a larger number exists.
const C75: &str = r#"[]
module C12-T03-FALSE-ENSURES
  sort SortS{} []
  symbol Lbla{}() : SortS{} []
  symbol Lblb{}() : SortS{} []
  symbol Lblc{}() : SortS{} []
  symbol Lbld{}() : SortS{} []
  symbol Lblf{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbld{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lbla{}(), Lblb{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lbla{}(), Lblc{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lbla{}(), Lbld{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblb{}(), Lblc{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblb{}(), Lbld{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblc{}(), Lbld{}())) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lbla{}()), \top{R} ())), \equals{SortS{}, R} (Lblf{}(X0:SortS{}), \and{SortS{}} (Lblb{}(), \equals{SortS{}, SortS{}} (Lbla{}(), Lblb{}())))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Y:SortS{}), \top{R} ())), \equals{SortS{}, R} (Lblf{}(X0:SortS{}), \and{SortS{}} (Lblc{}(), \top{SortS{}} ()))) [owise{}()]
  axiom{} \rewrites{SortS{}} (Lbld{}(), Lblf{}(Lbla{}())) []
endmodule []
"#;

/// c75's shape: the one rule `d => f(a)` applies at `d` and its right side has no value there,
/// with no rule of a larger number. Under `applied-blocks` `d` has no successor and is not final
/// (the end is {}); under `undefined-rhs-does-not-block` no rule applies to `d`, which is final
/// (the end is {d}). So the step depends on the parameter by finality alone: in both execution
/// modes a default-mode run takes `applied-blocks` and records it on its one leaf, `d`'s
/// undefined step, and a strict run stops at `d` at the parameter's open point, taking no
/// reading.
#[test]
fn a_lone_rule_with_an_undefined_right_side_depends_on_the_parameter_by_finality() {
    let definition = BackendDefinition::internalize(
        &parse_definition(C75).expect("the text parses"),
        "C12-T03-FALSE-ENSURES",
    )
    .expect("the text loads");
    let start = subject(&definition, "Lbld{}()");
    let printed_start = format!("{:?}", start.term);
    for execution_mode in [ExecutionMode::All, ExecutionMode::Any] {
        for reading_mode in [ReadingMode::Default, ReadingMode::Strict] {
            let result = execute(
                &definition,
                start.clone(),
                ExecutionOptions {
                    max_depth: 2,
                    mode: execution_mode,
                    reading_mode,
                    ..ExecutionOptions::default()
                },
            );
            let context = format!("{execution_mode:?} {reading_mode:?}: {result:#?}");
            let [leaf] = result.leaves.as_slice() else {
                panic!("one leaf: {context}");
            };
            assert_eq!(
                format!("{:?}", leaf.pattern.term),
                printed_start,
                "{context}"
            );
            let readings = leaf
                .readings()
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>();
            match reading_mode {
                ReadingMode::Strict => {
                    assert!(
                        matches!(
                            &leaf.halt_reason,
                            HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                                points,
                                ..
                            }) if *points == OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
                        ),
                        "{context}"
                    );
                    assert_eq!(readings, [], "{context}");
                }
                _ => {
                    assert!(
                        matches!(&leaf.halt_reason, HaltReason::Trivial { .. }),
                        "{context}"
                    );
                    assert_eq!(readings, [APPLIED_BLOCKS], "{context}");
                }
            }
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
            reason:
                IndeterminateReason::OpenPoint {
                    rule_id, points, ..
                },
            pattern,
        } => {
            assert_eq!(pattern, zero);
            (rule_id, points)
        }
        other => panic!("unexpected step: {other:#?}"),
    };
    let expected = (
        "divides".to_owned(),
        OpenPoints::from(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT),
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

/// A candidate whose right side the step shows defined under `g`'s ceil axiom, and whose
/// successor only its normalization finds `\bottom`, is no dependence on the parameter either:
/// under the axiom the right side has a value, so the rule applies under both readings, in
/// strict mode too, which neither stops at the open point nor takes a reading. The normalization
/// contradicts the axiom at `g(0)`, and the run records that contradiction, naming the axiom, on
/// the result's list and on the `Trivial` leaf whose halt rests on it, observed by the rule whose
/// successor it normalized, and not as a withheld claim. `contradictedTotal`, which names a
/// `total` claim, stays absent.
#[test]
fn a_right_side_a_contradicted_ceil_axiom_shows_defined_records_the_axiom() {
    let mut rules = CEIL_G_AXIOM.to_vec();
    rules.extend([TRUSTED_CEIL, FALLBACK]);
    records_the_axiom(
        &rules,
        ZERO,
        "trusted-ceil",
        "ceil-g",
        r#"g{}(\dv{SortInt{}}("0"))"#,
    );
}

/// The same sentence written as a `simplification` claim (kk:t217-simp-ens: a claim, which no
/// reading trusts) is withheld at the unhooked `g`: the step does not show `b(g(0))` defined by
/// it and finds the right side undefined itself, the parameter's open point, as with no ceil
/// sentence (strict mode stops there, default mode takes `applied-blocks`). The claim check still
/// observes the written claim false at `g(0)` and records it as a withheld claim: a diagnostic of
/// the text, on which no step rests. The cause contrast is the axiom form above, which the step
/// applies.
#[test]
fn a_right_side_a_contradicted_ceil_claim_is_withheld_and_recorded_as_withheld() {
    let mut rules = CEIL_G.to_vec();
    rules.extend([TRUSTED_CEIL, FALLBACK]);
    at_the_open_point(
        &rules,
        ZERO,
        "trusted-ceil",
        "ceil-g",
        r#"g{}(\dv{SortInt{}}("0"))"#,
        Recorded::WithheldClaim,
    );
}

/// A ceil axiom whose condition is `\top` at the instance only once simplified,
/// `\ceil(g2(X)) = (X =/=Int 5)`, is false at `g2(0)`, which `g2`'s equation makes `\bottom`. The
/// load cannot show `b(g2(X))` defined by it (the condition is open there), and the step, deciding
/// its obligation at `a(0)`, finds the right side undefined itself: the parameter's open point,
/// as for a right side with no ceil sentence (strict mode stops there, default mode takes
/// `applied-blocks` and gives the undefined step). The evaluation of `g2(0)` contradicts the
/// axiom as the analysis reads it, and the run records that, ground, in both modes.
#[test]
fn a_right_side_a_contradicted_guarded_ceil_axiom_records_the_axiom() {
    let mut rules = CEIL_G_GUARDED_AXIOM.to_vec();
    rules.extend([TRUSTED_GUARDED_CEIL, FALLBACK]);
    at_the_open_point(
        &rules,
        ZERO,
        "trusted-guarded-ceil",
        "ceil-g2",
        r#"g2{}(\dv{SortInt{}}("0"))"#,
        Recorded::Axiom,
    );
}

/// The same guarded sentence written as a `simplification` claim is withheld at the unhooked
/// `g2` (kk:t217-simp-ens): the step reaches the same open point, and no record of the claim is
/// a basis: any record names it as a withheld claim. The cause contrast is the axiom form above,
/// recorded as a sentence of the theory.
#[test]
fn a_right_side_a_contradicted_guarded_ceil_claim_is_withheld_and_no_basis() {
    let mut rules = CEIL_G_GUARDED.to_vec();
    rules.extend([TRUSTED_GUARDED_CEIL, FALLBACK]);
    at_the_open_point(
        &rules,
        ZERO,
        "trusted-guarded-ceil",
        "ceil-g2",
        r#"g2{}(\dv{SortInt{}}("0"))"#,
        Recorded::NoBasis,
    );
}

/// What a run records of the ceil sentence a test names.
#[derive(Clone, Copy, Debug)]
enum Recorded {
    /// Its ground record, observed by the rule, as a sentence of the theory.
    Axiom,
    /// Its ground record, observed by the rule, as a withheld claim (`withheld_claim`).
    WithheldClaim,
    /// No record of it as a sentence of the theory: any record of it is of a withheld claim.
    NoBasis,
}

/// The run from `from` over `rules`, in every execution and reading mode, whose step finds its
/// right side undefined itself: one leaf at `from`, the parameter's open point in strict mode,
/// and in default mode `rule`'s undefined step under `applied-blocks`; in both, the result's list
/// carries what `recorded` says of the ceil sentence `lemma` at `application`.
fn at_the_open_point(
    rules: &[&str],
    from: &str,
    rule_label: &str,
    lemma: &str,
    application: &str,
    recorded: Recorded,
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
                                points,
                                ..
                            }) if *points == OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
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
            let names = |withheld: bool| {
                result.contradicted_claims.iter().any(|claim| {
                    claim.ceil_equation().is_some_and(|ceil| {
                        ceil.label.as_deref() == Some(lemma)
                            && ceil.application == application
                            && ceil.withheld_claim == withheld
                            // An axiom carries the mark, a withheld claim never does.
                            && ceil.axiom != withheld
                    }) && claim
                        .rule
                        .as_ref()
                        .is_some_and(|rule| rule.label.as_deref() == Some(rule_label))
                        && claim.ground
                })
            };
            let as_sentence = result.contradicted_claims.iter().any(|claim| {
                claim.ceil_equation().is_some_and(|ceil| {
                    ceil.label.as_deref() == Some(lemma) && !ceil.withheld_claim
                })
            });
            match recorded {
                Recorded::Axiom => assert!(names(false), "{context}"),
                Recorded::WithheldClaim => {
                    assert!(names(true) && !as_sentence, "{context}");
                }
                Recorded::NoBasis => assert!(!as_sentence, "{context}"),
            }
        }
    }
}

/// The run from `from` over `rules`, in every execution and reading mode: one `Trivial` leaf of
/// `rule`, without `contradictedTotal` and taking no reading, which with the result's list
/// carries the ground record of the ceil axiom `axiom` at `application`, observed by `rule`, as
/// a sentence of the theory (not a withheld claim); and, with the claim checks off, the same leaf
/// and no record.
fn records_the_axiom(rules: &[&str], from: &str, rule_label: &str, axiom: &str, application: &str) {
    let definition = load(rules);
    let zero = subject(&definition, from);
    let application = internal_term(&definition, application);
    let names_the_lemma = |claim: &k_rust_backend::path_facts::ContradictedClaim| {
        claim.ceil_equation().is_some_and(|ceil| {
            ceil.label.as_deref() == Some(axiom)
                && ceil.application == application
                && !ceil.withheld_claim
                && ceil.axiom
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
    at_the_open_point(
        &rules,
        FIVE,
        "trusted-mod",
        "ceil-mod",
        r#"modInt{}(\dv{SortInt{}}("5"), \dv{SortInt{}}("0"))"#,
        Recorded::WithheldClaim,
    );
}

/// The same with `/Int`: `\ceil(I1 /Int I2) = \top` is contradicted at `5 /Int 0`, which
/// `INT.tdiv` gives no value.
#[test]
fn a_ceil_lemma_a_division_refutes_records_the_lemma() {
    let mut rules = CEIL_DIV_TOP.to_vec();
    rules.extend([TRUSTED_DIV, FALLBACK]);
    at_the_open_point(
        &rules,
        FIVE,
        "trusted-div",
        "ceil-div-top",
        r#"divInt{}(\dv{SortInt{}}("5"), \dv{SortInt{}}("0"))"#,
        Recorded::WithheldClaim,
    );
}

/// A right side a ceil lemma a builtin refutes would show defined: `\ceil(I1 %Int I2) = \top`
/// carries `simplification`, so it is a claim (kk:t217), not a sentence of the theory, and at
/// `INT.tmod`'s hooked head it is applied only where a host-domain row decides the same condition.
/// kk:t31's row decides `I2 =/=Int 0`, not `\top`, so the claim is withheld at every site and
/// the load does not show `b(X %Int 0)` defined. The step at `a(5)` then finds its right side
/// undefined itself, by the row: the parameter's open point, as with no lemma written. The
/// claim check still observes the written claim against the hook at `5 %Int 0`, where it is
/// false, and records it: a diagnostic of the text, on which no step rests.
#[test]
fn a_right_side_a_withheld_ceil_lemma_a_builtin_refutes_is_the_open_point_and_records_the_lemma() {
    let mut rules = CEIL_MOD.to_vec();
    rules.extend([TRUSTED_MOD_ZERO, FALLBACK]);
    at_the_open_point(
        &rules,
        FIVE,
        "trusted-mod-zero",
        "ceil-mod",
        r#"modInt{}(\dv{SortInt{}}("5"), \dv{SortInt{}}("0"))"#,
        Recorded::WithheldClaim,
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
    fn symbolic_step(rules: &[&str]) -> Result<usize, OpenPoints> {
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
                reason: IndeterminateReason::OpenPoint { points, .. },
                ..
            } => Err(points),
            RewriteResult::Branch { branches, .. } => Ok(branches.len()),
            RewriteResult::Finished(_) => Ok(1),
            other => panic!("unexpected step: {other:#?}"),
        }
    }

    /// On `a(Y)` the undefined sub-case at `Y = 0` depends on the parameter whatever the rule
    /// index holds of a larger number: beside the fallback, which applies there, the instance
    /// steps to `c(0)` under `undefined-rhs-does-not-block`; with no rule of a larger number
    /// (`divides` alone, or beside `d(X) => c(X)`, stored under another root) or one that applies
    /// at no instance of the sub-case (`a(1) => c(1)`), it is final under that reading. Under
    /// `applied-blocks` it has no successor and is not final, so without a default scope the
    /// step answers the open point in every case.
    #[test]
    fn a_symbolic_step_depends_whatever_its_index_holds_of_a_larger_number() {
        for rules in [
            &[DIVIDES][..],
            &[DIVIDES, ELSEWHERE][..],
            &[DIVIDES, FALLBACK][..],
            &[DIVIDES, AT_ONE_LATER][..],
        ] {
            assert_eq!(
                symbolic_step(rules),
                Err(OpenPoints::from(
                    OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
                )),
                "{rules:?}"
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
                    reason: IndeterminateReason::OpenPoint { points, .. },
                    ..
                } if points == OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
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
                            points,
                            ..
                        })) if rule_id == "divides"
                            && *points == OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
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
    ) -> (Result<usize, OpenPoints>, Vec<ParameterReading>) {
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
                reason: IndeterminateReason::OpenPoint { points, .. },
                ..
            } => Err(points),
            RewriteResult::Branch { branches, .. } => Ok(branches.len()),
            RewriteResult::Finished(_) => Ok(1),
            other => panic!("unexpected step: {other:#?}"),
        };
        (step, scope.readings().to_vec())
    }

    /// On the symbolic `q(a(Y), Z)` the first rule gives `b(10 /Int Y)` where `Y =/= 0` and
    /// leaves an undefined sub-case at `Y = 0`. `q(d(X), C) => c(X)` clashes with the subject at
    /// `a` against `d`, two symbols declared `constructor`: it applies at no instance, so the
    /// sub-case is final under `undefined-rhs-does-not-block`. `q(a(X), d(W))` meets the
    /// subject's variable `Z` with `d(W)`, so it may give an instance of the sub-case a
    /// successor under that reading. Under `applied-blocks` the sub-case has no successor and is
    /// not final, so beside either sibling strict mode answers the open point and default mode
    /// records `applied-blocks`.
    #[test]
    fn a_symbolic_sibling_clashing_at_a_constructor_still_depends_on_the_parameter() {
        for sibling in [PAIR_CLASH, PAIR_MAY] {
            assert_eq!(
                pair_step(sibling, ReadingMode::Strict),
                (
                    Err(OpenPoints::from(
                        OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
                    )),
                    vec![]
                ),
                "{sibling}"
            );
            assert_eq!(
                pair_step(sibling, ReadingMode::Default),
                (
                    Ok(1),
                    vec![ParameterReading {
                        parameter: APPLIED_BLOCKS.0,
                        reading: APPLIED_BLOCKS.1,
                    }]
                ),
                "{sibling}"
            );
        }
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
    ) -> (Result<usize, OpenPoints>, Vec<ParameterReading>) {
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
                reason: IndeterminateReason::OpenPoint { points, .. },
                ..
            } => Err(points),
            RewriteResult::Branch { branches, .. } => Ok(branches.len()),
            RewriteResult::Finished(_) => Ok(1),
            other => panic!("unexpected step: {other:#?}"),
        };
        (step, scope.readings().to_vec())
    }

    /// On the symbolic `q(a(Y), e("v"))` the first rule leaves an undefined sub-case at `Y = 0`,
    /// and `q(a(X), e("u"))` meets the subject only at the literals `"u"` and `"v"`. Whether the
    /// sibling applies there decides nothing of the step: if it does the sub-case has a
    /// successor under `undefined-rhs-does-not-block`, and if not it is final, while under
    /// `applied-blocks` it has neither. So whether the two literals are apart (at a `Key` with no
    /// hook, sentence (a) of `hookless-token-literal`; at a `Key` hooked `STRING.String`, two
    /// distinct strings) is not read: in both modes and at both sorts the step takes no reading
    /// of `hookless-token-literal`, strict mode answers the open point of
    /// `rule-blocks-with-undefined-result` and default mode records only `applied-blocks`.
    #[test]
    fn a_symbolic_sibling_meeting_the_subject_at_two_literals_reads_neither_literal() {
        const HOOKLESS_KEY: &str = r#"sort SortKey{} [hasDomainValues{}()]"#;
        const HOOKED_KEY: &str =
            r#"hooked-sort SortKey{} [hook{}("STRING.String"), hasDomainValues{}()]"#;
        for key in [HOOKLESS_KEY, HOOKED_KEY] {
            assert_eq!(
                keyed_step(key, ReadingMode::Default),
                (
                    Ok(1),
                    vec![ParameterReading {
                        parameter: APPLIED_BLOCKS.0,
                        reading: APPLIED_BLOCKS.1,
                    }]
                ),
                "{key}"
            );
            assert_eq!(
                keyed_step(key, ReadingMode::Strict),
                (
                    Err(OpenPoints::from(
                        OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
                    )),
                    vec![]
                ),
                "{key}"
            );
        }
    }
}
