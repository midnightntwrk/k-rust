//! Run coverage (`crate::coverage`): an execution that asks for it reports every rule and
//! equation it applied, wherever the backend applied it, and every one whose condition it began
//! to decide for a matched instance.
//!
//! The axioms carry labels and no `UNIQUE_ID`, so each one's id is its label.

use std::{collections::BTreeSet, panic::AssertUnwindSafe};

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::{
    coverage::{
        ConditionAtom, ConditionCollection, ConditionNode, ConditionRecord, EquationScope,
        RecordedValue, RuleConditions, RunCoverage, Truth, Verdict, collect, collect_offering,
        collect_recording, note_applied, note_matched, note_offered, note_served, offer, replay,
        suspend,
    },
    definition::BackendDefinition,
    rewrite::{
        ExecutionMode, ExecutionOptions, ExecutionResult, HaltReason, IndeterminateReason, Pattern,
        execute, execute_with_io_state, execute_with_solver,
    },
    rule::Predicate,
    search::ResultModality,
    smt::{Satisfiability, SmtError, SmtSolver, Validity},
    stop::Stoppable,
    substitution::Substitution,
    term::{Sort, Term, Variable},
    transition::ExecutionIoState,
};

const TRUE: &str = r#"\dv{SortBool{}}("true")"#;

fn int(value: i64) -> String {
    format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
}

/// A function equation `head(X) = rhs requires requires` over one `Int` argument `X`.
fn equation(label: &str, head: &str, sort: &str, rhs: &str, requires: &str, attrs: &str) -> String {
    let requires = if requires.is_empty() {
        r"\top{R}()".to_owned()
    } else {
        format!(r"\equals{{SortBool{{}}, R}}({requires}, {TRUE})")
    };
    format!(
        r#"
            axiom{{R}} \implies{{R}}(
                \and{{R}}({requires}, \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, X:SortInt{{}}), \top{{R}}())),
                \equals{{{sort}, R}}({head}{{}}(X0:SortInt{{}}), \and{{{sort}}}({rhs}, \top{{{sort}}}()))
            ) [label{{}}("{label}"){attrs}]"#
    )
}

/// A rewrite rule `lhs => rhs requires requires ensures ensures` of sort `SortS`; a condition is
/// a Boolean term, or a matching-logic equality written out.
fn rule(label: &str, lhs: &str, rhs: &str, requires: &str, ensures: &str, attrs: &str) -> String {
    let condition = |condition: &str| {
        if condition.is_empty() {
            r"\top{SortS{}}()".to_owned()
        } else if condition.starts_with(r"\equals") || condition.starts_with(r"\and") {
            condition.to_owned()
        } else {
            format!(r"\equals{{SortBool{{}}, SortS{{}}}}({condition}, {TRUE})")
        }
    };
    format!(
        r#"
            axiom{{}} \rewrites{{SortS{{}}}}(
                \and{{SortS{{}}}}({lhs}, {requires}),
                \and{{SortS{{}}}}({rhs}, {ensures})
            ) [label{{}}("{label}"){attrs}]"#,
        requires = condition(requires),
        ensures = condition(ensures),
    )
}

const A: &str = "A:SortInt{}";
const X: &str = "X:SortInt{}";

fn definition() -> BackendDefinition {
    let zero = int(0);
    let one = int(1);
    let two = int(2);
    let axioms = vec![
        // Equations.
        equation("norm", "norm", "SortInt{}", X, "", ""),
        equation("normE", "normE", "SortInt{}", X, "", ""),
        equation(
            "part",
            "part",
            "SortInt{}",
            &format!("tot{{}}({X})"),
            &format!("geInt{{}}({X}, {zero})"),
            "",
        ),
        equation(
            "tot",
            "tot",
            "SortInt{}",
            &format!("plus{{}}({X}, {X})"),
            "",
            "",
        ),
        equation("inner", "inner", "SortInt{}", X, "", ""),
        equation(
            "outer",
            "outer",
            "SortInt{}",
            &one,
            &format!("geInt{{}}(inner{{}}({X}), {zero})"),
            "",
        ),
        equation("outerow", "outer", "SortInt{}", &zero, "", r#", owise{}()"#),
        equation("normR", "normR", "SortInt{}", X, "", ""),
        equation("owg", "owg", "SortInt{}", X, "", ""),
        equation(
            "owf1",
            "owf",
            "SortInt{}",
            &one,
            &format!("eqInt{{}}(owg{{}}({X}), {zero})"),
            "",
        ),
        equation("owf2", "owf", "SortInt{}", &two, "", r#", owise{}()"#),
        equation("unused", "unused", "SortInt{}", X, "", ""),
        // Ceil and predicate equations. The ceil equations are axioms: a ceil claim at a head no
        // hook carries is withheld (`definedness::ceil_claim_gate`).
        format!(
            r#"
            axiom{{R}} \implies{{R}}(
                \top{{R}}(),
                \equals{{R, R}}(
                    \ceil{{SortInt{{}}, R}}(pu{{}}({X})),
                    \and{{R}}(\equals{{SortBool{{}}, R}}(geInt{{}}({X}, {zero}), {TRUE}), \top{{R}}())
                )
            ) [label{{}}("puCeil")]"#
        ),
        format!(
            r#"
            axiom{{R}} \implies{{R}}(
                \top{{R}}(),
                \equals{{R, R}}(\ceil{{SortInt{{}}, R}}(pv{{}}({X})), \and{{R}}(\top{{R}}(), \top{{R}}()))
            ) [label{{}}("pvCeil")]"#
        ),
        format!(
            r#"
            axiom{{R}} \implies{{R}}(
                \and{{R}}(\equals{{SortBool{{}}, R}}(geInt{{}}({X}, {zero}), {TRUE}), \top{{R}}()),
                \equals{{R, R}}(\ceil{{SortInt{{}}, R}}(pc{{}}({X})), \and{{R}}(\top{{R}}(), \top{{R}}()))
            ) [label{{}}("pcCeil")]"#
        ),
        format!(
            r#"
            axiom{{R, Q}} \implies{{R}}(
                \top{{R}}(),
                \equals{{Q, R}}(
                    \equals{{SortInt{{}}, Q}}(pi{{}}({X}), {zero}),
                    \and{{Q}}(\top{{Q}}(), \top{{Q}}())
                )
            ) [label{{}}("piZero"), simplification{{}}()]"#
        ),
        // Rewrite rules.
        rule(
            "load",
            &format!("load{{}}({A})"),
            "halt{}()",
            &format!("eqInt{{}}(norm{{}}({A}), {A})"),
            "",
            "",
        ),
        rule(
            "ens",
            &format!("ens{{}}({A})"),
            "halt{}()",
            "",
            &format!("eqInt{{}}(normE{{}}({A}), {A})"),
            "",
        ),
        rule(
            "rhsp",
            &format!("rhsp{{}}({A})"),
            &format!("val{{}}(part{{}}({A}))"),
            "",
            "",
            "",
        ),
        rule(
            "rhst",
            &format!("rhst{{}}({A})"),
            &format!("val{{}}(tot{{}}({A}))"),
            "",
            "",
            "",
        ),
        rule(
            "eqreq",
            &format!("eqreq{{}}({A})"),
            &format!("val{{}}(outer{{}}({A}))"),
            "",
            "",
            "",
        ),
        rule(
            "rejHigh",
            &format!("rej{{}}({A})"),
            "fault{}()",
            &format!("ltInt{{}}(normR{{}}({A}), {zero})"),
            "",
            r#", priority{}("40")"#,
        ),
        rule("rej", &format!("rej{{}}({A})"), "halt{}()", "", "", ""),
        // `hop(A)` steps to `ow(A)`; on a state whose variable is spelled like the rules' `A`,
        // the step and the probe of `hopLow` both rename the rule apart, and the observed
        // bindings of the next step name its renamed variable.
        rule(
            "hop",
            &format!("hop{{}}({A})"),
            &format!("ow{{}}({A})"),
            "",
            "",
            "",
        ),
        rule(
            "hopLow",
            &format!("hop{{}}({A})"),
            "fault{}()",
            "",
            "",
            r#", priority{}("60")"#,
        ),
        // A rule below the productive group of `rej(A)`, never tried (`offered`).
        rule(
            "rejLow",
            &format!("rej{{}}({A})"),
            "fault{}()",
            "",
            "",
            r#", priority{}("60")"#,
        ),
        rule(
            "ow",
            &format!("ow{{}}({A})"),
            &format!("val{{}}(owf{{}}({A}))"),
            "",
            "",
            "",
        ),
        rule(
            "ru",
            &format!("ru{{}}({A})"),
            &format!("val{{}}(pu{{}}({A}))"),
            "",
            "",
            "",
        ),
        rule(
            "rv",
            &format!("rv{{}}({A})"),
            &format!("val{{}}(pv{{}}({A}))"),
            "",
            "",
            "",
        ),
        rule(
            "rc",
            &format!("rc{{}}({A})"),
            &format!("val{{}}(pc{{}}({A}))"),
            "",
            "",
            "",
        ),
        rule(
            "rp",
            &format!("rp{{}}({A})"),
            "halt{}()",
            &format!(r"\equals{{SortInt{{}}, SortS{{}}}}(pi{{}}({A}), {zero})"),
            "",
            "",
        ),
        rule("ndA", "nd{}()", "mid1{}()", "", "", ""),
        rule("ndB", "nd{}()", "mid2{}()", "", "", ""),
        rule("mid1", "mid1{}()", "halt{}()", "", "", ""),
        rule("mid2", "mid2{}()", "halt{}()", "", "", ""),
        rule(
            "nar",
            &format!("nw{{}}(wp{{}}({A}))"),
            "halt{}()",
            &format!("geInt{{}}({A}, {zero})"),
            "",
            "",
        ),
        // Definedness decisions about an operand a conditional does not evaluate.
        equation(
            "pdEq",
            "pd",
            "SortInt{}",
            X,
            &format!("geInt{{}}({X}, {zero})"),
            "",
        ),
        format!(
            r#"
            axiom{{R}} \implies{{R}}(
                \top{{R}}(),
                \equals{{R, R}}(
                    \ceil{{SortInt{{}}, R}}(pq{{}}({X})),
                    \and{{R}}(\equals{{SortBool{{}}, R}}(geInt{{}}({X}, {zero}), {TRUE}), \top{{R}}())
                )
            ) [label{{}}("pqCeil")]"#
        ),
        equation("prEq", "pr", "SortInt{}", X, "", ""),
        rule(
            "d1",
            &format!("d1{{}}({A})"),
            &format!("val{{}}(ite{{}}(geInt{{}}({A}, {zero}), {A}, pd{{}}({A})))"),
            "",
            "",
            "",
        ),
        rule(
            "d2",
            &format!("d2{{}}({A})"),
            &format!("val{{}}(ite{{}}(ltInt{{}}({A}, {zero}), {zero}, pq{{}}({A})))"),
            "",
            "",
            "",
        ),
        rule(
            "d4",
            &format!("d4{{}}({A})"),
            &format!("val{{}}(ite{{}}({TRUE}, {zero}, pr{{}}({A})))"),
            "",
            "",
            "",
        ),
        // A discharge that decides one equation's condition and applies another.
        format!(
            r#"
            axiom{{R}} \implies{{R}}(
                \top{{R}}(),
                \equals{{R, R}}(
                    \ceil{{SortInt{{}}, R}}(pw{{}}({X})),
                    \and{{R}}(\equals{{SortBool{{}}, R}}(gate{{}}({X}), {TRUE}), \top{{R}}())
                )
            ) [label{{}}("pwCeil")]"#
        ),
        equation(
            "gateNo",
            "gate",
            "SortBool{}",
            r#"\dv{SortBool{}}("false")"#,
            r#"\dv{SortBool{}}("false")"#,
            "",
        ),
        equation("gateYes", "gate", "SortBool{}", TRUE, "", r#", owise{}()"#),
        rule(
            "rw",
            &format!("rw{{}}({A})"),
            &format!("val{{}}(pw{{}}({A}))"),
            "",
            "",
            "",
        ),
        // `rw` with a guard: its discharge is `rw`'s.
        rule(
            "rwg",
            &format!("rwg{{}}({A})"),
            &format!("val{{}}(pw{{}}({A}))"),
            &format!("geInt{{}}({A}, {one})"),
            "",
            "",
        ),
    ];
    let unary = [
        "val", "load", "ens", "rhsp", "rhst", "eqreq", "rej", "ow", "ru", "rv", "rc", "rp", "d1",
        "d2", "d4", "rw", "hop", "rwg",
    ]
    .map(|name| {
        format!(
            "symbol {name}{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]"
        )
    })
    .join("\n");
    let nullary = ["halt", "fault", "nd", "mid1", "mid2"]
        .map(|name| {
            format!("symbol {name}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]")
        })
        .join("\n");
    let total = [
        "norm", "normE", "tot", "inner", "outer", "normR", "owg", "owf", "unused", "pi",
    ]
    .map(|name| {
        format!("symbol {name}{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]")
    })
    .join("\n");
    let partial = ["part", "pu", "pv", "pc", "pd", "pq", "pr", "pw"]
        .map(|name| format!("symbol {name}{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]"))
        .join("\n");
    let source = format!(
        r#"[]
        module MAIN
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            sort SortS{{}} []
            sort SortW{{}} []
            hooked-symbol plus{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
            hooked-symbol geInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.ge"), smt-hook{{}}(">=")]
            hooked-symbol ltInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.lt"), smt-hook{{}}("<")]
            hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
            hooked-symbol ite{{}}(SortBool{{}}, SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("KEQUAL.ite")]
            symbol gate{{}}(SortInt{{}}) : SortBool{{}} [function{{}}(), total{{}}()]
            symbol wp{{}}(SortInt{{}}) : SortW{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol nw{{}}(SortW{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            {unary}
            {nullary}
            {total}
            {partial}
            {axioms}
        endmodule []"#,
        axioms = axioms.join("\n"),
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

fn term(definition: &BackendDefinition, source: &str) -> Term {
    definition
        .internalize_term(&parse_pattern(source).expect("term should parse"), &[])
        .expect("term should internalize")
}

fn ground(definition: &BackendDefinition, source: &str) -> Pattern {
    Pattern {
        term: term(definition, source),
        constraints: Vec::new(),
    }
}

fn collecting() -> ExecutionOptions {
    ExecutionOptions {
        collect_coverage: true,
        ..ExecutionOptions::default()
    }
}

/// [`collect`] under agreement pruning's telemetry (`coverage::with_prune_telemetry`).
fn collect_telemetry<T>(action: impl FnOnce() -> T) -> (T, RunCoverage) {
    crate::coverage::with_prune_telemetry(true, || collect(action))
}

fn ids(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|name| (*name).to_owned()).collect()
}

/// The coverage the run reported.
fn coverage(result: &ExecutionResult) -> &RunCoverage {
    result
        .coverage
        .as_ref()
        .expect("the run collected its coverage")
}

/// Run `program` with coverage, and check that collecting changed nothing else: the result
/// without the option is the same, with no coverage (j).
fn covered(definition: &BackendDefinition, program: &str) -> (ExecutionResult, RunCoverage) {
    let initial = ground(definition, program);
    let mut result = execute(definition, initial.clone(), collecting());
    let plain = execute(definition, initial, ExecutionOptions::default());
    assert_eq!(
        plain.coverage, None,
        "{program}: coverage was not asked for"
    );
    let coverage = result
        .coverage
        .take()
        .expect("the run collected its coverage");
    assert_eq!(result, plain, "{program}: collecting changed the result");
    (result, coverage)
}

fn assert_coverage(coverage: &RunCoverage, applied: &[&str], matched: &[&str], program: &str) {
    assert_eq!(coverage.applied, ids(applied), "{program}: applied");
    assert_eq!(coverage.matched, ids(matched), "{program}: matched");
    assert!(
        !coverage.matched.contains("unused"),
        "{program}: an equation the run never reaches is in no set (h)"
    );
}

fn halt_reasons(result: &ExecutionResult) -> Vec<&HaltReason> {
    result.leaves.iter().map(|leaf| &leaf.halt_reason).collect()
}

/// (a) An equation used only in a rule's `requires`.
#[test]
fn an_equation_of_a_rule_requires_is_applied() {
    let definition = definition();
    let program = format!("load{{}}({})", int(1));
    let (_, coverage) = covered(&definition, &program);
    assert_coverage(&coverage, &["load", "norm"], &["load", "norm"], &program);
}

/// (b) An equation used only in a rule's `ensures`.
#[test]
fn an_equation_of_a_rule_ensures_is_applied() {
    let definition = definition();
    let program = format!("ens{{}}({})", int(1));
    let (_, coverage) = covered(&definition, &program);
    assert_coverage(&coverage, &["ens", "normE"], &["ens", "normE"], &program);
}

/// (c) A partial function in a right-hand side is evaluated during the step: its equation and
/// the equation it calls are applied.
#[test]
fn the_equations_of_a_partial_right_hand_side_are_applied() {
    let definition = definition();
    let program = format!("rhsp{{}}({})", int(1));
    let (result, coverage) = covered(&definition, &program);
    assert_eq!(
        result.leaves[0].pattern.term,
        term(&definition, &format!("val{{}}({})", int(2)))
    );
    assert_coverage(
        &coverage,
        &["rhsp", "part", "tot"],
        &["rhsp", "part", "tot"],
        &program,
    );
}

/// (c) A total function in a right-hand side is evaluated during the step when the step runs
/// with execution I/O.
#[test]
fn the_equation_of_a_right_hand_side_evaluated_with_execution_io_is_applied() {
    let definition = definition();
    let program = format!("rhst{{}}({})", int(1));
    let initial = ground(&definition, &program);
    let result = execute_with_io_state(
        &definition,
        initial,
        collecting(),
        ExecutionIoState::new(Vec::new()),
    );
    assert_eq!(
        result.leaves[0].pattern.term,
        term(&definition, &format!("val{{}}({})", int(2)))
    );
    assert_coverage(
        coverage(&result),
        &["rhst", "tot"],
        &["rhst", "tot"],
        &program,
    );
}

/// (d) An equation used in another equation's `requires`, during state simplification.
#[test]
fn an_equation_of_another_equations_requires_is_applied() {
    let definition = definition();
    let program = format!("eqreq{{}}({})", int(1));
    let (_, coverage) = covered(&definition, &program);
    assert_coverage(
        &coverage,
        &["eqreq", "outer", "inner"],
        &["eqreq", "outer", "inner"],
        &program,
    );
}

/// (e) A higher-priority rule whose `requires` is refuted is matched, not applied; the equation
/// its condition evaluated is applied.
#[test]
fn a_refuted_higher_priority_rule_is_matched_only() {
    let definition = definition();
    let program = format!("rej{{}}({})", int(5));
    let (_, coverage) = covered(&definition, &program);
    assert_coverage(
        &coverage,
        &["rej", "normR"],
        &["rejHigh", "rej", "normR"],
        &program,
    );
}

/// (f) The refuted competitor of an `owise` equation is matched only.
#[test]
fn a_refuted_competitor_of_an_owise_equation_is_matched_only() {
    let definition = definition();
    let program = format!("ow{{}}({})", int(5));
    let (_, coverage) = covered(&definition, &program);
    assert_coverage(
        &coverage,
        &["ow", "owf2", "owg"],
        &["ow", "owf1", "owf2", "owg"],
        &program,
    );
}

/// (g1) An unconditional ceil equation of an uninterpreted partial function decides whether the
/// step is defined, through the definedness analysis, and is applied either way.
#[test]
fn an_unconditional_ceil_equation_deciding_a_step_is_applied() {
    let definition = definition();
    let defined = format!("ru{{}}({})", int(1));
    let (result, coverage) = covered(&definition, &defined);
    assert!(
        matches!(halt_reasons(&result)[..], [HaltReason::Stuck]),
        "{:?}",
        halt_reasons(&result)
    );
    assert_coverage(&coverage, &["ru", "puCeil"], &["ru", "puCeil"], &defined);

    let undefined = format!("ru{{}}({})", int(-1));
    let (result, coverage) = covered(&definition, &undefined);
    assert!(
        matches!(
            halt_reasons(&result)[..],
            [HaltReason::Trivial { rule_id: Some(rule), .. }] if rule == "ru"
        ),
        "{:?}",
        halt_reasons(&result)
    );
    assert_coverage(&coverage, &["ru", "puCeil"], &["ru", "puCeil"], &undefined);
}

/// (g2) A ceil equation that discharged a rule's definedness at load is carried on the rule and
/// applied by a run that builds the rule's result, where the rule would otherwise decide the
/// obligation the discharge removed.
#[test]
fn a_ceil_equation_that_discharged_a_rule_at_load_is_applied() {
    let definition = definition();
    let discharged_by = |label: &str| {
        definition
            .rewrite_theory()
            .values()
            .flat_map(|groups| groups.values().flatten())
            .find(|rule| rule.rule.attributes.label.as_deref() == Some(label))
            .map(|rule| (*rule.rule.computed_attributes.discharged_by).clone())
            .map(|discharge| (discharge.applied, discharge.matched))
            .expect("the rule is in the definition")
    };
    assert_eq!(discharged_by("rv"), (ids(&["pvCeil"]), ids(&["pvCeil"])));
    // `puCeil` leaves `ru` an obligation, so the load does not discharge it; `rhst` has no
    // partial symbol, so there was nothing to discharge.
    assert_eq!(discharged_by("ru"), Default::default());
    assert_eq!(discharged_by("rhst"), Default::default());
    // The discharge of `rw` decided `gateNo`'s condition (refuted) and applied `gateYes`.
    assert_eq!(
        discharged_by("rw"),
        (
            ids(&["pwCeil", "gateYes"]),
            ids(&["pwCeil", "gateYes", "gateNo"])
        )
    );

    let program = format!("rv{{}}({})", int(-1));
    let (result, coverage) = covered(&definition, &program);
    assert!(
        matches!(halt_reasons(&result)[..], [HaltReason::Stuck]),
        "{:?}",
        halt_reasons(&result)
    );
    assert_coverage(&coverage, &["rv", "pvCeil"], &["rv", "pvCeil"], &program);

    let program = format!("rw{{}}({})", int(1));
    let (_, coverage) = covered(&definition, &program);
    assert_coverage(
        &coverage,
        &["rw", "pwCeil", "gateYes"],
        &["rw", "pwCeil", "gateYes", "gateNo"],
        &program,
    );
}

/// (g2) The equations that discharged a guarded rule's definedness stand for the obligation its
/// result's construction would decide, which a rule whose `requires` is refuted never reaches:
/// `rwg(0)` matches `rwg` and refutes its guard, so neither `pwCeil` nor `gateYes` is applied,
/// and neither, nor `gateNo`, is matched. `rwg(1)` holds the guard and builds the result: the
/// discharge is reported as `rw`'s is. A run that holds the guard and stops before the rule's
/// step (`rwg` a cut point) built the result all the same, and reports the discharge.
#[test]
fn a_discharge_is_reported_where_the_rule_builds_its_result() {
    let definition = definition();
    let program = format!("rwg{{}}({})", int(0));
    let (result, refuted) = covered(&definition, &program);
    assert!(
        matches!(halt_reasons(&result)[..], [HaltReason::Stuck]),
        "{:?}",
        halt_reasons(&result)
    );
    assert_coverage(&refuted, &[], &["rwg"], &program);
    let program = format!("rwg{{}}({})", int(1));
    let (_, held) = covered(&definition, &program);
    assert_coverage(
        &held,
        &["rwg", "pwCeil", "gateYes"],
        &["rwg", "pwCeil", "gateYes", "gateNo"],
        &program,
    );
    let result = execute(
        &definition,
        ground(&definition, &program),
        ExecutionOptions {
            cut_point_rules: BTreeSet::from(["rwg".to_owned()]),
            ..collecting()
        },
    );
    assert_coverage(
        coverage(&result),
        &["rwg", "pwCeil", "gateYes"],
        &["rwg", "pwCeil", "gateYes", "gateNo"],
        &program,
    );
}

/// (g2) The equations that discharged a rule's definedness record no bindings: their instances
/// ran at load, on the rule's own terms, and no instance of the run bound anything for them.
/// `rw(1)` applies `pwCeil` and `gateYes` and records neither an operand head nor a binder value
/// of theirs, though the collection names every symbol and selects their binders; `rw`'s own
/// operand is an `Int`, with no head.
#[test]
fn a_discharge_records_no_bindings() {
    use crate::coverage::BindingCollection;
    let definition = definition();
    let program = format!("rw{{}}({})", int(1));
    let result = execute(
        &definition,
        ground(&definition, &program),
        ExecutionOptions {
            collect_bindings: Some(
                BindingCollection::new(["rw", "val", "pw", "gate", "geInt"])
                    .with_binder("pwCeil", "X", 8)
                    .with_binder("gateYes", "X", 8)
                    .with_binder("rw", "A", 8),
            ),
            ..collecting()
        },
    );
    let run = coverage(&result);
    assert!(run.applied.contains("pwCeil"), "{run:?}");
    assert!(run.applied.contains("gateYes"), "{run:?}");
    let bindings = run.bindings.as_ref().expect("the run collected bindings");
    assert!(bindings.operands.is_empty(), "{bindings:?}");
    assert_eq!(
        bindings
            .binders
            .iter()
            .map(|values| values.binder.axiom.as_str())
            .collect::<Vec<_>>(),
        ["rw"],
        "{bindings:?}"
    );
}

/// D1: the value of one function-equation step decides the definedness of an operand that
/// `KEQUAL.ite` does not evaluate (`deferred::decide_defined`).
#[test]
fn an_equation_step_deciding_a_deferred_operand_is_applied() {
    let definition = definition();
    let program = format!("d1{{}}({})", int(5));
    let (result, coverage) = covered(&definition, &program);
    assert!(
        matches!(halt_reasons(&result)[..], [HaltReason::Stuck]),
        "{:?}",
        halt_reasons(&result)
    );
    assert_coverage(&coverage, &["d1", "pdEq"], &["d1", "pdEq"], &program);
}

/// D2: an unconditional ceil equation refutes the definedness of an operand that `KEQUAL.ite`
/// does not evaluate.
#[test]
fn a_ceil_equation_deciding_a_deferred_operand_is_applied() {
    let definition = definition();
    let program = format!("d2{{}}({})", int(-5));
    let (result, coverage) = covered(&definition, &program);
    assert!(
        halt_reasons(&result)
            .iter()
            .all(|reason| matches!(reason, HaltReason::Trivial { .. })),
        "{:?}",
        halt_reasons(&result)
    );
    assert_coverage(&coverage, &["d2", "pqCeil"], &["d2", "pqCeil"], &program);
}

/// D4: one function-equation step establishes the definedness of a symbolic operand that
/// `KEQUAL.ite` does not evaluate.
#[test]
fn a_single_equation_step_deciding_a_deferred_operand_is_applied() {
    let definition = definition();
    let initial = ground(&definition, &format!("d4{{}}({A})"));
    let result = execute(&definition, initial, collecting());
    assert!(
        matches!(halt_reasons(&result)[..], [HaltReason::Stuck]),
        "{:?}",
        halt_reasons(&result)
    );
    assert_coverage(coverage(&result), &["d4", "prEq"], &["d4", "prEq"], "d4(A)");
}

/// (g2) A conditional ceil equation, which the definedness analysis does not use, is applied by
/// the predicate simplifier on a symbolic input whose path condition holds its `requires`.
#[test]
fn a_conditional_ceil_equation_on_a_symbolic_input_is_applied() {
    let definition = definition();
    let initial = Pattern {
        term: term(&definition, &format!("rc{{}}({A})")),
        constraints: vec![Predicate::Equals(
            term(&definition, &format!("geInt{{}}({A}, {})", int(0))),
            term(&definition, TRUE),
        )],
    };
    let result = execute(&definition, initial, collecting());
    assert!(
        matches!(halt_reasons(&result)[..], [HaltReason::Stuck]),
        "{:?}",
        halt_reasons(&result)
    );
    assert_coverage(
        coverage(&result),
        &["rc", "pcCeil"],
        &["rc", "pcCeil"],
        "rc(A)",
    );
}

/// (g2) A predicate equation that decides a rule's matching-logic `requires` is applied.
#[test]
fn a_predicate_equation_is_applied() {
    let definition = definition();
    let program = format!("rp{{}}({})", int(1));
    let (result, coverage) = covered(&definition, &program);
    assert_eq!(result.leaves[0].pattern.term, term(&definition, "halt{}()"));
    assert_coverage(&coverage, &["rp", "piZero"], &["rp", "piZero"], &program);
}

/// The sets cover the whole explored tree: the rules of a path whose leaf a state-set merge
/// drops are in them, and they are the path-set run's.
#[test]
fn the_sets_cover_paths_a_state_set_merge_drops() {
    let definition = definition();
    let initial = ground(&definition, "nd{}()");
    let state_set = execute(&definition, initial.clone(), collecting());
    let path_set = execute(
        &definition,
        initial,
        ExecutionOptions {
            result_modality: ResultModality::PathSet,
            ..collecting()
        },
    );
    assert_eq!(state_set.leaves.len(), 1);
    assert_eq!(path_set.leaves.len(), 2);
    let every = ["ndA", "ndB", "mid1", "mid2"];
    assert_coverage(coverage(&state_set), &every, &every, "nd");
    assert_eq!(coverage(&state_set), coverage(&path_set));
}

/// A solver that finds every query satisfiable and decides no validity: narrowing conditions
/// are not refuted, and an unclear `requires` stays undecided.
struct SatisfiableSolver;

impl SmtSolver for SatisfiableSolver {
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
        checked: &[Predicate],
    ) -> Stoppable<Result<Validity, SmtError>> {
        Ok(if checked.is_empty() {
            Ok(Validity::Valid)
        } else {
            Err(SmtError::Unavailable)
        })
    }
}

/// (k) A rule matched through unification with a narrowing condition the solver does not
/// refute, whose `requires` is left undecided, is matched and not applied.
#[test]
fn a_narrowed_rule_with_an_undecided_requires_is_matched_only() {
    let definition = definition();
    let initial = ground(&definition, "nw{}(Y:SortW{})");
    let result = execute_with_solver(&definition, initial, collecting(), &SatisfiableSolver);
    assert!(
        matches!(halt_reasons(&result)[..], [HaltReason::Indeterminate(_)]),
        "{:?}",
        halt_reasons(&result)
    );
    assert_coverage(coverage(&result), &[], &["nar"], "nw(Y)");
}

/// A solver that refutes every satisfiability query: a narrowing condition ends the attempt.
struct UnsatisfiableSolver;

impl SmtSolver for UnsatisfiableSolver {
    fn is_sat(
        &self,
        _predicates: &[Predicate],
        _substitution: &Substitution,
    ) -> Stoppable<Result<Satisfiability, SmtError>> {
        Ok(Ok(Satisfiability::Unsat))
    }

    fn check_predicates(
        &self,
        _known: &[Predicate],
        _substitution: &Substitution,
        checked: &[Predicate],
    ) -> Stoppable<Result<Validity, SmtError>> {
        Ok(if checked.is_empty() {
            Ok(Validity::Valid)
        } else {
            Err(SmtError::Unavailable)
        })
    }
}

/// A rule whose left-hand side matched the state but whose attempt ended before its `requires`,
/// here at a narrowing condition the solver refutes, competed at the state: it is offered, and
/// in neither other list, since no condition of it was decided.
#[test]
fn a_rule_refuted_before_its_requires_is_offered_only() {
    let definition = definition();
    let initial = ground(&definition, "nw{}(Y:SortW{})");
    let options = ExecutionOptions {
        collect_offered: true,
        ..collecting()
    };
    let result = execute_with_solver(&definition, initial, options, &UnsatisfiableSolver);
    let coverage = coverage(&result);
    assert_eq!(coverage.applied, ids(&[]));
    assert_eq!(coverage.matched, ids(&[]));
    assert_eq!(coverage.offered, Some(ids(&["nar"])));
}

/// (i) A nested collection feeds the outer one; `suspend` hides what is reported inside it.
#[test]
fn a_nested_collection_feeds_the_outer_one_and_suspend_hides_reports() {
    let ((), outer) = collect(|| {
        note_applied("a");
        let ((), inner) = collect(|| {
            note_matched("b");
            note_applied("c");
            suspend(|| note_applied("hidden-inner"));
        });
        assert_eq!(inner.applied, ids(&["c"]));
        assert_eq!(inner.matched, ids(&["b", "c"]));
        suspend(|| {
            note_applied("hidden");
            note_matched("hidden");
        });
        note_matched("d");
    });
    assert_eq!(outer.applied, ids(&["a", "c"]));
    assert_eq!(outer.matched, ids(&["a", "b", "c", "d"]));
}

/// (i) A collection whose action unwinds restores the flag and the outer collection: nothing
/// the action reported reaches the outer one, and nothing is collected once every collection
/// is closed.
#[test]
fn a_collection_restores_the_state_when_its_action_unwinds() {
    let ((), outer) = collect(|| {
        note_applied("before");
        let unwound = std::panic::catch_unwind(AssertUnwindSafe(|| {
            collect(|| {
                note_applied("lost");
                panic!("unwinds");
            })
        }));
        assert!(unwound.is_err());
        note_applied("after");
        let unwound = std::panic::catch_unwind(AssertUnwindSafe(|| {
            suspend(|| panic!("unwinds"));
        }));
        assert!(unwound.is_err());
        note_matched("after-suspend");
    });
    assert_eq!(outer.applied, ids(&["after", "before"]));
    assert_eq!(outer.matched, ids(&["after", "after-suspend", "before"]));

    note_applied("outside");
    let ((), empty) = collect(|| {});
    assert_eq!(empty, RunCoverage::default());
}

/// `replay` reports each set of a stored coverage to the set it was collected in.
#[test]
fn a_replayed_coverage_feeds_each_set_it_holds() {
    let ((), stored) = collect(|| {
        note_matched("tried");
        note_applied("used");
    });
    let ((), replayed) = collect(|| replay(&stored));
    assert_eq!(replayed, stored);
    assert_eq!(replayed.applied, ids(&["used"]));
    assert_eq!(replayed.matched, ids(&["tried", "used"]));
}

/// A counting collection reports, beside the sets, how many times each id was reported to
/// `applied`: its keys are `applied`; reports under `suspend` and in an unwound collection
/// count nothing, a nested collection's counts are added when it closes, and a replay counts
/// one report of each id it replays. A collection that does not count has the same sets and no
/// counts.
#[test]
fn a_counting_collection_counts_each_report_to_applied() {
    let action = || {
        note_applied("a");
        note_applied("a");
        note_applied("b");
        note_matched("m");
        note_matched("m");
        suspend(|| note_applied("a"));
        let ((), inner) = collect(|| {
            note_applied("a");
            note_applied("c");
            note_applied("c");
        });
        assert_eq!(inner.applied_counts, None);
        let unwound = std::panic::catch_unwind(AssertUnwindSafe(|| {
            collect(|| {
                note_applied("a");
                panic!("unwinds");
            })
        }));
        assert!(unwound.is_err());
        replay(&inner);
    };
    let ((), counted) = collect_recording(false, true, false, None, None, action);
    assert_eq!(counted.applied, ids(&["a", "b", "c"]));
    assert_eq!(counted.matched, ids(&["a", "b", "c", "m"]));
    assert_eq!(
        counted.applied_counts,
        Some(
            [("a", 4), ("b", 1), ("c", 3)]
                .into_iter()
                .map(|(id, count)| (id.to_owned(), count))
                .collect()
        )
    );
    let ((), plain) = collect(action);
    assert_eq!(plain.applied_counts, None);
    assert_eq!(
        plain,
        RunCoverage {
            applied_counts: None,
            ..counted
        }
    );
}

/// An execution that asks for counts receives them keyed by `applied`, and asking changes
/// nothing else in the result; without `collect_counts` it receives none.
#[test]
fn an_execution_reports_counts_only_when_asked_and_asking_changes_nothing_else() {
    let definition = definition();
    let program = format!("rhsp{{}}({})", int(1));
    let initial = ground(&definition, &program);
    let mut counted = execute(
        &definition,
        initial.clone(),
        ExecutionOptions {
            collect_counts: true,
            ..collecting()
        },
    );
    let mut plain = execute(&definition, initial, collecting());
    let counted_coverage = counted
        .coverage
        .take()
        .expect("the run collected its coverage");
    let plain_coverage = plain
        .coverage
        .take()
        .expect("the run collected its coverage");
    assert_eq!(counted, plain, "asking for counts changed the result");
    assert_eq!(plain_coverage.applied_counts, None);
    let counts = counted_coverage
        .applied_counts
        .clone()
        .expect("the run counted");
    assert_eq!(
        counts.keys().cloned().collect::<BTreeSet<_>>(),
        counted_coverage.applied
    );
    assert!(counts.values().all(|count| *count >= 1));
    assert_eq!(counts["rhsp"], 1);
    assert_eq!(
        RunCoverage {
            applied_counts: None,
            ..counted_coverage
        },
        plain_coverage
    );
}

/// The offered level is collected only by a collection that offers: `note_offered` reports
/// nothing elsewhere, and an offering collection unions `matched` (with `applied`) into it.
#[test]
fn offered_is_collected_only_by_an_offering_collection() {
    let ((), plain) = collect(|| {
        note_offered("ignored");
        note_matched("m");
    });
    assert_eq!(plain.offered, None);
    let ((), offering) = collect_offering(true, || {
        note_offered("o");
        note_matched("m");
        note_applied("a");
        // A collection opened inside, such as a rule's load-time discharge, does not offer, and
        // its other sets feed the outer one.
        let ((), inner) = collect(|| {
            note_offered("inner-offered");
            note_applied("inner");
        });
        assert_eq!(inner.offered, None);
        suspend(|| note_offered("hidden"));
    });
    assert_eq!(offering.applied, ids(&["a", "inner"]));
    assert_eq!(offering.matched, ids(&["a", "inner", "m"]));
    assert_eq!(offering.offered, Some(ids(&["a", "inner", "m", "o"])));
    let ((), replayed) = collect_offering(true, || replay(&offering));
    assert_eq!(replayed, offering);
}

/// An offer's probe runs isolated from the run: it reports to no set, counts no work but one
/// `Counter::CoverageOfferMatches`, and an axiom already in a set is not probed again.
#[test]
fn an_offer_probe_is_isolated_and_runs_once_per_axiom() {
    use k_rust_kore::measure::{self, Counter};
    let before = measure::snapshot();
    let ((), coverage) = collect_offering(true, || {
        offer("hit", || {
            note_applied("leaked");
            note_matched("leaked");
            measure::bump(Counter::RewriteSteps);
            true
        });
        offer("miss", || false);
        offer("hit", || panic!("an offered axiom is not probed again"));
        note_matched("seen");
        offer("seen", || panic!("a matched axiom is not probed"));
    });
    let delta = measure::snapshot().delta(&before);
    assert_eq!(coverage.applied, ids(&[]));
    assert_eq!(coverage.matched, ids(&["seen"]));
    assert_eq!(coverage.offered, Some(ids(&["hit", "seen"])));
    assert_eq!(delta.get(Counter::RewriteSteps), 0);
    assert_eq!(delta.get(Counter::CoverageOfferMatches), 2);
    // Without an offering collection no probe runs.
    let ((), _) = collect(|| offer("never", || panic!("not offering")));
    offer("never", || panic!("no collection"));
}

/// (a) A rule of a priority group below the productive one, whose left-hand side matches the
/// state, is offered; asking for it changes nothing else in the result, under either mode.
#[test]
fn a_lower_priority_rule_is_offered_and_asking_changes_nothing_else() {
    let definition = definition();
    let program = format!("rej{{}}({})", int(5));
    for mode in [ExecutionMode::All, ExecutionMode::Any] {
        let options = ExecutionOptions {
            mode,
            ..collecting()
        };
        let mut offered = execute(
            &definition,
            ground(&definition, &program),
            ExecutionOptions {
                collect_offered: true,
                ..options.clone()
            },
        );
        let mut plain = execute(&definition, ground(&definition, &program), options);
        let levels = offered.coverage.take().unwrap();
        let without = plain.coverage.take().unwrap();
        assert_eq!(without.offered, None);
        assert_eq!(
            offered, plain,
            "{mode:?}: asking for offered changed the result"
        );
        assert_eq!(levels.applied, without.applied);
        assert_eq!(levels.matched, without.matched);
        assert_eq!(levels.applied, ids(&["normR", "rej"]), "{mode:?}");
        assert_eq!(
            levels.matched,
            ids(&["normR", "rej", "rejHigh"]),
            "{mode:?}"
        );
        assert_eq!(
            levels.offered,
            Some(ids(&["normR", "rej", "rejHigh", "rejLow"])),
            "{mode:?}"
        );
    }
}

/// Asking for `offered` changes nothing else (the probes are isolated): every program of this
/// file's definition, ground and symbolic, under both modes and both result modalities, bounded,
/// gives the same result and the same counters (but `Counter::CoverageOfferMatches`) with the
/// option on and off. `crates/k-rust/tests/all/offered_inertness.rs` is the same oracle over the
/// facade's fixtures and the light IMP corpus.
#[test]
fn asking_for_offered_changes_no_result_and_no_counter() {
    use k_rust_kore::measure::{self, Counter};
    let definition = definition();
    let unary = [
        "val", "load", "ens", "rhsp", "rhst", "eqreq", "rej", "ow", "ru", "rv", "rc", "rp", "d1",
        "d2", "d4", "rw", "hop",
    ];
    let mut programs = vec!["nd{}()".to_owned(), "halt{}()".to_owned()];
    for name in unary {
        for argument in [int(5), int(-1), int(0), A.to_owned()] {
            programs.push(format!("{name}{{}}({argument})"));
        }
    }
    let mut inputs = programs
        .iter()
        .map(|program| (program.clone(), term(&definition, program)))
        .collect::<Vec<_>>();
    // A state whose variable is spelled like the rules' internalized `A`: every attempt and
    // every probe of a rule over `A` renames it apart, and the observed bindings name the
    // renamed variables, so a probe that took a renamed-apart name from the run would show.
    let rule_a = crate::substitution::Substitution::from([(
        crate::term::Variable::new("A", crate::term::Sort::simple("SortInt")),
        Term::variable(crate::term::Variable::new(
            "Rule#A",
            crate::term::Sort::simple("SortInt"),
        )),
    )]);
    for name in ["hop", "rej", "ow", "d1"] {
        let program = format!("{name}{{}}({A})");
        let renamed = crate::substitution::substitute(&term(&definition, &program), &rule_a);
        inputs.push((format!("{name}(Rule#A)"), renamed));
    }
    let mut probing = 0;
    for (program, subject) in &inputs {
        let initial = Pattern {
            term: subject.clone(),
            constraints: Vec::new(),
        };
        for mode in [ExecutionMode::All, ExecutionMode::Any] {
            for result_modality in [ResultModality::PathSet, ResultModality::StateSet] {
                let options = ExecutionOptions {
                    mode,
                    result_modality,
                    max_work: Some(200),
                    max_depth: 200,
                    max_breadth: Some(16),
                    ..collecting()
                };
                let run = |offered: bool, observed: bool| {
                    let before = measure::snapshot();
                    let options = ExecutionOptions {
                        collect_offered: offered,
                        ..options.clone()
                    };
                    let result = if observed {
                        // The observed bindings name the rules' renamed-apart variables.
                        crate::rewrite::execute_observed(
                            &definition,
                            initial.clone(),
                            options,
                            &crate::transition::ObservationOptions::all(),
                        )
                    } else {
                        execute(&definition, initial.clone(), options)
                    };
                    (result, measure::snapshot().delta(&before))
                };
                for observed in [false, true] {
                    let (mut on, on_counters) = run(true, observed);
                    let (mut off, off_counters) = run(false, observed);
                    let context = format!(
                        "{program} under {mode:?} {result_modality:?}, observed {observed}"
                    );
                    let on_coverage = on.coverage.as_mut().unwrap();
                    let offered = on_coverage.offered.take().expect("offered was asked for");
                    assert!(on_coverage.matched.is_subset(&offered), "{context}");
                    probing += usize::from(offered.len() > on_coverage.matched.len());
                    assert_eq!(off.coverage.as_ref().unwrap().offered, None, "{context}");
                    off.coverage.as_mut().unwrap().offered = None;
                    assert_eq!(on, off, "{context}: offered on, then off");
                    let differing = on_counters
                        .iter()
                        .zip(off_counters.iter())
                        .filter(|((name, on), (_, off))| {
                            *name != Counter::CoverageOfferMatches.name() && on != off
                        })
                        .collect::<Vec<_>>();
                    assert!(differing.is_empty(), "{context}: counters {differing:?}");
                }
            }
        }
    }
    assert!(probing > 0, "some run offers an axiom it never tried");
}

/// The options of a run that records the condition entries of `rules`, with the default caps.
fn recording(rules: &[&str]) -> ExecutionOptions {
    ExecutionOptions {
        collect_conditions: Some(ConditionCollection::new(rules.iter().copied())),
        ..collecting()
    }
}

/// The condition records the run reported.
fn conditions(result: &ExecutionResult) -> &[RuleConditions] {
    coverage(result)
        .conditions
        .as_deref()
        .expect("the run recorded condition entries")
}

/// The one record of the one rule the run recorded.
fn only_record(result: &ExecutionResult) -> &ConditionRecord {
    let [rule] = conditions(result) else {
        panic!("{:?}", conditions(result))
    };
    let [record] = &rule.records[..] else {
        panic!("{rule:?}")
    };
    record
}

fn int_value(definition: &BackendDefinition, value: i64) -> RecordedValue {
    RecordedValue::Value(term(definition, &int(value)))
}

fn variable_a() -> Variable {
    Variable::new("A", Sort::simple("SortInt"))
}

/// An atom that reads the record's one binding, `A`.
fn atom(
    head: &str,
    hook: Option<&str>,
    operands: Vec<RecordedValue>,
    value: Truth,
) -> ConditionNode {
    ConditionNode::Atom(ConditionAtom {
        head: Some(head.to_owned()),
        hook: hook.map(str::to_owned),
        operands,
        reads: vec![0],
        value,
    })
}

/// The conjunct `\equals(child, true)` of a K `requires child`.
fn holds(child: ConditionNode) -> ConditionNode {
    let value = match child.value() {
        Truth::True => Truth::True,
        Truth::False | Truth::Undefined => Truth::False,
        Truth::Undecided => Truth::Undecided,
    };
    ConditionNode::Equals {
        literal: true,
        child: Box::new(child),
        value,
    }
}

/// G-7: the entry into a blocked rule's `requires` is recorded with the bindings of the
/// variables the condition reads, as the rule names them, the condition with every node's truth
/// (`rejHigh`'s `normR(A) <Int 0` at `A = 5` is `5 <Int 0`, false, so the conjunct is false),
/// and the attempt's verdict, refuted.
#[test]
fn a_blocked_rules_bindings_and_failing_atom_are_recorded() {
    let definition = definition();
    let initial = ground(&definition, &format!("rej{{}}({})", int(5)));
    let result = execute(&definition, initial, recording(&["rejHigh"]));
    assert_coverage(
        coverage(&result),
        &["rej", "normR"],
        &["rejHigh", "rej", "normR"],
        "rej(5)",
    );
    assert_eq!(
        conditions(&result),
        [RuleConditions {
            rule: "rejHigh".to_owned(),
            records: vec![ConditionRecord {
                bindings: vec![(variable_a(), int_value(&definition, 5))],
                condition: vec![holds(atom(
                    "ltInt",
                    Some("INT.lt"),
                    vec![int_value(&definition, 5), int_value(&definition, 0)],
                    Truth::False,
                ))],
                verdict: Some(Verdict::Refuted),
                chosen: false,
            }],
            truncated: false,
        }]
    );
}

/// A condition that holds is recorded alike, true, with the verdict held; a rule not asked for,
/// or whose condition was never entered, has no entry.
#[test]
fn a_holding_condition_is_recorded_and_unrequested_rules_are_not() {
    let definition = definition();
    let initial = ground(&definition, &format!("load{{}}({})", int(4)));
    let result = execute(&definition, initial, recording(&["load", "rejHigh", "ens"]));
    assert_eq!(
        conditions(&result),
        [RuleConditions {
            rule: "load".to_owned(),
            records: vec![ConditionRecord {
                bindings: vec![(variable_a(), int_value(&definition, 4))],
                condition: vec![holds(atom(
                    "eqInt",
                    Some("INT.eq"),
                    vec![int_value(&definition, 4), int_value(&definition, 4)],
                    Truth::True,
                ))],
                verdict: Some(Verdict::Held),
                chosen: false,
            }],
            truncated: false,
        }]
    );
}

/// A matching-logic atom of a condition (`\equals(pi(A), 0)`) is recorded with its operands and
/// its truth; an operand left as an application of a function is marked unevaluated.
#[test]
fn a_predicate_atom_is_recorded_with_its_operands() {
    let definition = definition();
    let initial = ground(&definition, &format!("rp{{}}({})", int(3)));
    let result = execute(&definition, initial, recording(&["rp"]));
    let record = only_record(&result);
    assert_eq!(
        record.condition,
        [atom(
            r"\equals",
            None,
            vec![
                RecordedValue::Unevaluated(term(&definition, &format!("pi{{}}({})", int(3)))),
                int_value(&definition, 0),
            ],
            Truth::True,
        )]
    );
    assert_eq!(record.verdict, Some(Verdict::Held));
}

/// On a symbolic state the bindings and operands are marked symbolic and the atom the
/// evaluation does not decide is undecided, as is the attempt without a solver; the rule's
/// variable is named as the rule names it, also where the attempt renamed it apart from a state
/// variable spelled like it (`Rule#A`).
#[test]
fn symbolic_values_are_marked_and_variables_named_as_written() {
    let definition = definition();
    let int_sort = Sort::simple("SortInt");
    for state_variable in ["A", "Rule#A"] {
        let subject = Term::variable(Variable::new(state_variable, int_sort));
        let program = term(&definition, &format!("rej{{}}({A})"));
        let initial = Pattern {
            term: crate::substitution::substitute(
                &program,
                &crate::substitution::Substitution::from([(
                    Variable::new("A", int_sort),
                    subject.clone(),
                )]),
            ),
            constraints: Vec::new(),
        };
        let result = execute(&definition, initial, recording(&["rejHigh"]));
        let record = only_record(&result);
        assert_eq!(
            record.bindings,
            [(variable_a(), RecordedValue::Symbolic(subject.clone()))],
            "{state_variable}"
        );
        assert_eq!(
            record.condition,
            [holds(atom(
                "ltInt",
                Some("INT.lt"),
                vec![
                    RecordedValue::Symbolic(subject.clone()),
                    int_value(&definition, 0)
                ],
                Truth::Undecided,
            ))],
            "{state_variable}"
        );
        assert_eq!(record.verdict, Some(Verdict::Undecided), "{state_variable}");
    }
}

/// A value larger than `max_value_size` nodes is omitted; the truths are still recorded.
#[test]
fn values_above_the_size_cap_are_omitted() {
    let definition = definition();
    let initial = ground(&definition, &format!("rej{{}}({})", int(5)));
    let mut options = recording(&["rejHigh"]);
    options.collect_conditions.as_mut().unwrap().max_value_size = 0;
    let result = execute(&definition, initial, options);
    let record = only_record(&result);
    assert_eq!(record.bindings, [(variable_a(), RecordedValue::Omitted)]);
    assert_eq!(
        record.condition,
        [holds(atom(
            "ltInt",
            Some("INT.lt"),
            vec![RecordedValue::Omitted, RecordedValue::Omitted],
            Truth::False,
        ))]
    );
}

/// Without `collect_conditions` the coverage has no records, and without `collect_coverage`
/// the option records nothing.
#[test]
fn conditions_are_recorded_only_when_asked_with_coverage() {
    let definition = definition();
    let initial = ground(&definition, &format!("rej{{}}({})", int(5)));
    let plain = execute(&definition, initial.clone(), collecting());
    assert_eq!(coverage(&plain).conditions, None);
    let without_coverage = execute(
        &definition,
        initial,
        ExecutionOptions {
            collect_coverage: false,
            ..recording(&["rejHigh"])
        },
    );
    assert_eq!(without_coverage.coverage, None);
}

/// The definition of the stack-stop and budget regressions: `deep(N)` recurses `N` levels, not in
/// tail position, and `state => done(0) requires deep(depth) ==Int depth`.
fn deep_definition(depth: i64) -> BackendDefinition {
    let one = int(1);
    let zero = int(0);
    let requires = |requires: &str| format!(r"\equals{{SortBool{{}}, R}}({requires}, {TRUE})");
    let source = format!(
        r#"[]
        module MAIN
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            hooked-symbol subInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.sub"), smt-hook{{}}("-")]
            hooked-symbol addInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
            hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
            hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
            symbol deep{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
            sort SortS{{}} []
            symbol state{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
            symbol done{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            axiom{{R}} \implies{{R}}(
                \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, {zero}), \top{{R}}())),
                \equals{{SortInt{{}}, R}}(deep{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}}({zero}, \top{{SortInt{{}}}}()))
            ) [label{{}}("deep0")]
            axiom{{R}} \implies{{R}}(
                \and{{R}}({positive}, \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, N:SortInt{{}}), \top{{R}}())),
                \equals{{SortInt{{}}, R}}(
                    deep{{}}(X0:SortInt{{}}),
                    \and{{SortInt{{}}}}(addInt{{}}(deep{{}}(subInt{{}}(N:SortInt{{}}, {one})), {one}), \top{{SortInt{{}}}}())
                )
            ) [label{{}}("deepN")]
            {advance}
        endmodule []"#,
        positive = requires(&format!("gtInt{{}}(N:SortInt{{}}, {zero})")),
        advance = rule(
            "advance",
            "state{}()",
            &format!("done{{}}({zero})"),
            &format!("eqInt{{}}(deep{{}}({}), {})", int(depth), int(depth)),
            "",
            "",
        ),
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// Run `state` on an 8 MiB thread, with the simplifier's stack segments allowed or not, recording
/// `advance`'s entries or not, with a poll budget per record.
fn run_deep(segments: bool, record_polls: Option<u64>) -> ExecutionResult {
    run_deep_with(100_000, segments, record_polls, None)
}

/// [`run_deep`] at `depth`, with a step timeout or none.
fn run_deep_with(
    depth: i64,
    segments: bool,
    record_polls: Option<u64>,
    step_timeout: Option<std::time::Duration>,
) -> ExecutionResult {
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(move || {
            let work = || {
                let definition = deep_definition(depth);
                let initial = ground(&definition, "state{}()");
                let options = ExecutionOptions {
                    max_depth: 1,
                    step_timeout,
                    collect_conditions: record_polls.map(|polls| {
                        let mut collection = ConditionCollection::new(["advance"]);
                        collection.record_polls = polls;
                        collection
                    }),
                    ..collecting()
                };
                execute(&definition, initial, options)
            };
            if segments {
                work()
            } else {
                crate::nesting::with_simplification_stack_budget(0, work)
            }
        })
        .expect("the thread starts")
        .join()
        .expect("the run does not panic")
}

/// FZ-G7 review B1: a stop the record's own evaluation meets (here a lack of stack, with no
/// segment budget) is dismissed and reported, not dropped (which panics in a debug build), and
/// changes nothing in the run: the result is the unrecorded one, with the same stack-stop count,
/// and the record says which operand and nodes the stop left unknown and that the attempt
/// stopped.
#[test]
fn a_stop_in_a_records_evaluation_is_reported_and_changes_nothing_else() {
    let definition = deep_definition(100_000);
    let mut on = run_deep(false, Some(crate::coverage::DEFAULT_RECORD_POLLS));
    let off = run_deep(false, None);
    assert!(
        matches!(
            halt_reasons(&off)[..],
            [HaltReason::Stopped(crate::stop::StopCause::StackExhausted(
                _
            ))]
        ),
        "{:?}",
        halt_reasons(&off)
    );
    let record = only_record(&on).clone();
    assert_eq!(
        record.condition,
        [holds(ConditionNode::Atom(ConditionAtom {
            head: Some("eqInt".to_owned()),
            hook: Some("INT.eq".to_owned()),
            operands: vec![RecordedValue::Stopped, int_value(&definition, 100_000)],
            reads: Vec::new(),
            value: Truth::Undecided,
        }))]
    );
    assert_eq!(record.verdict, Some(Verdict::Stopped));
    on.coverage.as_mut().unwrap().conditions = None;
    assert_eq!(on, off);
}

/// FZ-G7 review S2: the record's evaluation runs off the run's clock and is bounded by its own
/// budget of polls, a function of its work: a budget too small to evaluate the operand leaves it
/// stopped (and, a spent budget staying spent, every later operand too) and the node undecided,
/// while the run, which the budget does not bound, decides the condition and applies the rule
/// exactly as without the record.
#[test]
fn a_records_own_budget_bounds_it_and_not_the_run() {
    let definition = deep_definition(100_000);
    let mut on = run_deep(true, Some(10));
    let off = run_deep(true, None);
    let record = only_record(&on).clone();
    assert_eq!(
        record.condition,
        [holds(ConditionNode::Atom(ConditionAtom {
            head: Some("eqInt".to_owned()),
            hook: Some("INT.eq".to_owned()),
            operands: vec![RecordedValue::Stopped, RecordedValue::Stopped],
            reads: Vec::new(),
            value: Truth::Undecided,
        }))]
    );
    assert_eq!(record.verdict, Some(Verdict::Held));
    assert!(coverage(&off).applied.contains("advance"));
    on.coverage.as_mut().unwrap().conditions = None;
    assert_eq!(on, off);
    // With the default budget the record evaluates the operand.
    let full = run_deep(true, Some(crate::coverage::DEFAULT_RECORD_POLLS));
    assert_eq!(
        only_record(&full).condition,
        [holds(ConditionNode::Atom(ConditionAtom {
            head: Some("eqInt".to_owned()),
            hook: Some("INT.eq".to_owned()),
            operands: vec![
                int_value(&definition, 100_000),
                int_value(&definition, 100_000)
            ],
            reads: Vec::new(),
            value: Truth::True,
        }))]
    );
}

/// FZ-G7 review N13: where the condition completes an incomplete match (`re(plus(A, B))` against
/// `re(3)` leaves `A` to the condition `\equals(A, 2)`), the attempt re-enters with the binding
/// it found: its first record, without `A`, is marked re-entered, and the re-entered attempts'
/// records have `A`; the last has the attempt's own verdict. The match condition `plus(A, B) = 3` does not
/// imply the condition; `plus(A, 1) = 3` would, and an implied condition over a variable the match
/// left open is kept all the same
/// (`an_implied_condition_over_a_variable_the_match_left_open_completes_the_match`).
#[test]
fn an_entry_completed_by_its_condition_is_marked_reentered() {
    let source = format!(
        r#"[]
        module MAIN
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            hooked-symbol plus{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
            sort SortS{{}} []
            symbol re{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol done{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            {rule}
        endmodule []"#,
        rule = rule(
            "reent",
            &format!("re{{}}(plus{{}}({A}, B:SortInt{{}}))"),
            &format!("done{{}}({A})"),
            &format!(r"\equals{{SortInt{{}}, SortS{{}}}}({A}, {})", int(2)),
            "",
            "",
        ),
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("internalizes");
    let initial = ground(&definition, &format!("re{{}}({})", int(3)));
    // The match condition `plus(A, B) = 3` needs a satisfiability answer before the `requires`.
    let result = execute_with_solver(
        &definition,
        initial,
        recording(&["reent"]),
        &SatisfiableSolver,
    );
    // The re-entered attempt's match condition `plus(2, B) = 3` has `B` alone open at
    // coefficient `1`, so it re-enters once more with `B = 1`, and the step ends at `done(2)`.
    let verdicts = assert_completed_at_two("plus(A, B)", &definition, &result);
    assert_eq!(
        verdicts,
        [
            (0, Some(Verdict::Reentered)),
            (1, Some(Verdict::Reentered)),
            (1, Some(Verdict::Held))
        ]
    );
}

/// The run of `re(plus(A, 1)) => done(A) requires <requires>` from `re(3)`, recording the
/// rule's conditions: the match leaves `A` to the condition under the match condition
/// `plus(A, 1) = 3`.
fn run_completed_by_condition(requires: &str) -> (BackendDefinition, ExecutionResult) {
    run_completed_by_condition_from(&format!("plus{{}}({A}, {})", int(1)), requires)
}

/// The run of `re(<argument>) => done(A) requires <requires>` from `re(3)`, recording the rule's
/// conditions: the match leaves the variables of `argument` to the condition under the match
/// condition `<argument> = 3`.
fn run_completed_by_condition_from(
    argument: &str,
    requires: &str,
) -> (BackendDefinition, ExecutionResult) {
    let source = format!(
        r#"[]
        module MAIN
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            hooked-symbol plus{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
            hooked-symbol minus{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.sub"), smt-hook{{}}("-")]
            hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
            sort SortS{{}} []
            symbol re{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol done{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            {rule}
        endmodule []"#,
        rule = rule(
            "reent",
            &format!("re{{}}({argument})"),
            &format!("done{{}}({A})"),
            requires,
            "",
            "",
        ),
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("internalizes");
    let initial = ground(&definition, &format!("re{{}}({})", int(3)));
    let result = execute_with_solver(
        &definition,
        initial,
        recording(&["reent"]),
        &SatisfiableSolver,
    );
    (definition, result)
}

/// Where the match leaves a variable to the condition and the match condition implies it
/// (`re(plus(A, 1))` against `re(3)`: `plus(A, 1) = 3` implies each condition below), the
/// condition is not discharged as implied: an atom over a variable the match left unbound
/// completes the match and is no fact in force (`simplify::MatchOpenScope`). The attempt
/// re-enters with `A = 2` and the step ends at `done(2)`, for the condition `\equals(A, 2)` and
/// for `A ==Int 2` required true. Discharging it left `A` without a value, so the rule could not
/// be applied though it applies. The match condition `plus(A, 1) = 3` now fixes `A = 2` itself
/// (`a_match_condition_with_the_open_variable_at_unit_coefficient_completes_the_match`), so this
/// pin no longer tells the kept condition from the match's own binding; telling them apart needs
/// a match condition the simplifier reads as implying `A = 2` that is not unit-linear in `A`,
/// which no pin here has.
/// Contrasts:
/// `an_entry_completed_by_its_condition_is_marked_reentered` (`plus(A, B)`, where the condition is
/// not implied and the attempt re-enters the same way), and
/// `a_linear_condition_with_the_open_variable_at_unit_coefficient_completes_the_match`.
#[test]
fn an_implied_condition_over_a_variable_the_match_left_open_completes_the_match() {
    let requires_forms = [
        format!(r"\equals{{SortInt{{}}, SortS{{}}}}({A}, {})", int(2)),
        format!(
            r#"\equals{{SortBool{{}}, SortS{{}}}}(eqInt{{}}({A}, {}), \dv{{SortBool{{}}}}("true"))"#,
            int(2)
        ),
    ];
    for requires in requires_forms {
        let (definition, result) = run_completed_by_condition(&requires);
        let [leaf] = result.leaves.as_slice() else {
            panic!("{requires}: {:?}", result.leaves)
        };
        assert_eq!(
            leaf.pattern.term,
            term(&definition, &format!("done{{}}({})", int(2))),
            "{requires}: {:?}",
            leaf.halt_reason
        );
        assert_eq!(
            leaf.pattern.constraints,
            Vec::new(),
            "{requires}: {:?}",
            leaf.pattern
        );
        let [rule] = conditions(&result) else {
            panic!("{requires}: {:?}", conditions(&result))
        };
        let verdicts = rule
            .records
            .iter()
            .map(|record| (record.bindings.len(), record.verdict))
            .collect::<Vec<_>>();
        assert_eq!(
            verdicts,
            [(0, Some(Verdict::Reentered)), (1, Some(Verdict::Held))],
            "{requires}"
        );
    }
}

/// The leaf `done(2)`, without constraints, and the rule's condition records of a run that
/// completes the match from its condition.
fn assert_completed_at_two(
    label: &str,
    definition: &BackendDefinition,
    result: &ExecutionResult,
) -> Vec<(usize, Option<Verdict>)> {
    let [leaf] = result.leaves.as_slice() else {
        panic!("{label}: {:?}", result.leaves)
    };
    assert_eq!(
        leaf.pattern.term,
        term(definition, &format!("done{{}}({})", int(2))),
        "{label}: {:?}",
        leaf.halt_reason
    );
    assert_eq!(
        leaf.pattern.constraints,
        Vec::new(),
        "{label}: {:?}",
        leaf.pattern
    );
    let [rule] = conditions(result) else {
        panic!("{label}: {:?}", conditions(result))
    };
    rule.records
        .iter()
        .map(|record| (record.bindings.len(), record.verdict))
        .collect()
}

/// The step from `re(3)` is left undecided at the rule's condition, naming it, which mentions
/// `A`: the term is not reported as a final state (`Stuck`), and no successor is claimed.
fn assert_undecided_at_condition(
    label: &str,
    definition: &BackendDefinition,
    result: &ExecutionResult,
) {
    let [leaf] = result.leaves.as_slice() else {
        panic!("{label}: {:?}", result.leaves)
    };
    assert_eq!(
        leaf.pattern.term,
        term(definition, &format!("re{{}}({})", int(3))),
        "{label}"
    );
    let HaltReason::Indeterminate(IndeterminateReason::Requires {
        rule_id,
        predicates,
    }) = &leaf.halt_reason
    else {
        panic!("{label}: {:?}", leaf.halt_reason)
    };
    assert_eq!(rule_id, "reent", "{label}");
    let [Predicate::Equals(left, _)] = predicates.as_slice() else {
        panic!("{label}: {predicates:?}")
    };
    assert!(
        left.attributes()
            .variables
            .iter()
            .any(|variable| variable.name.ends_with('A')),
        "{label}: {predicates:?}"
    );
}

/// `\equals(A +Int 0, 2)` and `\equals(5 -Int A, 3)`, beside the match condition
/// `plus(plus(A, B), 1) = 3` (two open variables, so it fixes neither), are each a linear integer
/// equality whose one atom is `A`, a variable the match left open, at coefficient `1` and `-1`:
/// by the integer hooks alone it holds exactly where `A` is `2`
/// (`confluence::conditions::solved_unit_linear_equality`). The attempt re-enters with `A = 2`,
/// as it does for `\equals(A, 2)`; the re-entered match condition `plus(plus(2, B), 1) = 3` then
/// has `B` alone open and fixes `B = 0`, and the step ends at `done(2)`. A record holds the
/// bindings of the `requires`' variables only: `A`, once bound. Contrast
/// `a_condition_that_fixes_no_unit_value_of_the_open_variable_leaves_the_step_undecided`, beside
/// the same match condition.
#[test]
fn a_linear_condition_with_the_open_variable_at_unit_coefficient_completes_the_match() {
    let two_open = format!("plus{{}}(plus{{}}({A}, B:SortInt{{}}), {})", int(1));
    let requires_forms = [
        format!(
            r"\equals{{SortInt{{}}, SortS{{}}}}(plus{{}}({A}, {}), {})",
            int(0),
            int(2)
        ),
        format!(
            r"\equals{{SortInt{{}}, SortS{{}}}}(minus{{}}({}, {A}), {})",
            int(5),
            int(3)
        ),
    ];
    for requires in requires_forms {
        let (definition, result) = run_completed_by_condition_from(&two_open, &requires);
        let verdicts = assert_completed_at_two(&requires, &definition, &result);
        assert_eq!(
            verdicts,
            [
                (0, Some(Verdict::Reentered)),
                (1, Some(Verdict::Reentered)),
                (1, Some(Verdict::Held))
            ],
            "{requires}"
        );
    }
}

/// A linear condition that does not fix the open variable at a unit coefficient binds nothing,
/// and the step is left undecided at it. Each is beside the match condition
/// `plus(plus(A, B), 1) = 3`, which has two variables the match left open and so fixes neither:
/// `\equals(A +Int A, 4)` has `A` at coefficient `2` (solving it would divide, which needs a
/// divisibility condition), and `\equals(A +Int B, 2)` has both open variables. The causes are
/// the coefficient and the second open variable: beside the same match condition,
/// `\equals(A +Int 0, 2)` (coefficient `1`,
/// `a_linear_condition_with_the_open_variable_at_unit_coefficient_completes_the_match`) completes
/// the match, and `\equals(A +Int B, 2)` beside `\equals(B, 0)` completes it too: the sum is
/// simplified under the sibling's equality to `A +Int 0 = 2`, where `A` is alone open, and the
/// attempt re-enters once with both `B = 0` and `A = 2`.
#[test]
fn a_condition_that_fixes_no_unit_value_of_the_open_variable_leaves_the_step_undecided() {
    let two_open = format!("plus{{}}(plus{{}}({A}, B:SortInt{{}}), {})", int(1));
    let doubled = format!(
        r"\equals{{SortInt{{}}, SortS{{}}}}(plus{{}}({A}, {A}), {})",
        int(4)
    );
    let (definition, result) = run_completed_by_condition_from(&two_open, &doubled);
    assert_undecided_at_condition(&doubled, &definition, &result);

    let summed = format!(
        r"\equals{{SortInt{{}}, SortS{{}}}}(plus{{}}({A}, B:SortInt{{}}), {})",
        int(2)
    );
    let (definition, result) = run_completed_by_condition_from(&two_open, &summed);
    assert_undecided_at_condition(&summed, &definition, &result);

    let with_b = format!(
        r"\and{{SortS{{}}}}({summed}, \equals{{SortInt{{}}, SortS{{}}}}(B:SortInt{{}}, {}))",
        int(0)
    );
    let (definition, result) = run_completed_by_condition_from(&two_open, &with_b);
    let verdicts = assert_completed_at_two(&with_b, &definition, &result);
    assert_eq!(
        verdicts,
        [(0, Some(Verdict::Reentered)), (2, Some(Verdict::Held))],
        "{with_b}"
    );
}

/// A match condition linear in the one variable the match left open, at coefficient `±1`,
/// completes the match: `plus(A, 1) = 3`, left by `re(plus(A, 1))` against `re(3)`, and
/// `minus(5, A) = 3`, left by `re(minus(5, A))`, each hold exactly where `A` is `2` by the integer
/// hooks alone (`confluence::conditions::solved_unit_linear_equality`). That is the one instance
/// of the left side at the subject, so the attempt re-enters with `A = 2` and, with no
/// `requires`, the step ends at `done(2)`. Contrast
/// `a_match_nothing_completes_leaves_the_step_undecided_not_stuck`, whose match condition has two
/// open variables.
#[test]
fn a_match_condition_with_the_open_variable_at_unit_coefficient_completes_the_match() {
    let arguments = [
        format!("plus{{}}({A}, {})", int(1)),
        format!("minus{{}}({}, {A})", int(5)),
    ];
    for argument in arguments {
        let (definition, result) = run_completed_by_condition_from(&argument, "");
        let verdicts = assert_completed_at_two(&argument, &definition, &result);
        // The `requires` (`\top`) has no variable, so neither record holds a binding.
        assert_eq!(
            verdicts,
            [(0, Some(Verdict::Reentered)), (0, Some(Verdict::Held))],
            "{argument}"
        );
    }
}

/// A term is reported terminal only where no rule applies to it in every model. Where nothing
/// completes the match `A` and `B` are left open by (`re(plus(plus(A, B), 1))` against `re(3)`:
/// the match condition has two open variables, so it fixes neither), whether the rule applies is
/// undecided at the pair the matcher did not decide: no `requires` (`\top`), and a `requires`
/// that restates the match condition (a fact in force, `\top` under it, and over `A` no
/// binding), each leave the step `Indeterminate` naming that pair, never `Stuck`, and claim no
/// successor. Contrasts:
/// `an_implied_condition_over_a_variable_the_match_left_open_completes_the_match`, where the
/// condition binds `A` and the step applies, and
/// `a_match_condition_with_the_open_variable_at_unit_coefficient_completes_the_match`, where the
/// match condition has `A` alone open.
#[test]
fn a_match_nothing_completes_leaves_the_step_undecided_not_stuck() {
    let two_open = format!("plus{{}}(plus{{}}({A}, B:SortInt{{}}), {})", int(1));
    let requires_forms = [
        String::new(),
        format!(r"\equals{{SortInt{{}}, SortS{{}}}}({two_open}, {})", int(3)),
    ];
    for requires in requires_forms {
        let (definition, result) = run_completed_by_condition_from(&two_open, &requires);
        let [leaf] = result.leaves.as_slice() else {
            panic!("{requires}: {:?}", result.leaves)
        };
        assert_eq!(
            leaf.pattern.term,
            term(&definition, &format!("re{{}}({})", int(3))),
            "{requires}"
        );
        let HaltReason::Indeterminate(IndeterminateReason::Match {
            rule_id, remainder, ..
        }) = &leaf.halt_reason
        else {
            panic!("{requires}: {:?}", leaf.halt_reason)
        };
        assert_eq!(rule_id, "reent", "{requires}");
        let [(rule_part, subject_part)] = remainder.as_slice() else {
            panic!("{requires}: {remainder:?}")
        };
        assert!(
            rule_part
                .attributes()
                .variables
                .iter()
                .any(|variable| variable.name.ends_with('A')),
            "{requires}: {remainder:?}"
        );
        assert_eq!(*subject_part, term(&definition, &int(3)), "{requires}");
    }
}

/// FZ-G7 review S2 (the reviewer's probe): with a step timeout 1.6 times the unrecorded step's
/// time, the recorded run ends as the unrecorded one does, since the record's work is not charged
/// to the step. Timing-dependent, so ignored by default; run it in an optimized build on a quiet
/// host (`a_records_own_budget_bounds_it_and_not_the_run` and the `timeout` tests check the
/// mechanism deterministically).
#[test]
#[ignore = "timing-dependent: run on a quiet host"]
fn a_step_deadline_meets_the_same_work_with_or_without_records() {
    let depth = 200_000;
    let polls = Some(crate::coverage::DEFAULT_RECORD_POLLS);
    let timed = |record_polls: Option<u64>, timeout| {
        let started = std::time::Instant::now();
        let result = run_deep_with(depth, true, record_polls, timeout);
        (result, started.elapsed())
    };
    let (_, off_time) = timed(None, None);
    let timeout = off_time.mul_f64(1.6);
    for round in 0..3 {
        let (off, _) = timed(None, Some(timeout));
        let (mut on, _) = timed(polls, Some(timeout));
        on.coverage.as_mut().unwrap().conditions = None;
        assert_eq!(
            halt_reasons(&on),
            halt_reasons(&off),
            "round {round}, timeout {timeout:?}"
        );
    }
}

/// Recording the condition entries of every rule changes nothing else in any result, on the
/// programs, modes and modalities of the offered test (renamed-apart states included), counts
/// no other work, and is deterministic: two runs record the same entries.
#[test]
fn asking_for_conditions_changes_no_result_and_no_counter() {
    use k_rust_kore::measure;
    let definition = definition();
    let rules = [
        "load", "ens", "rhsp", "rhst", "eqreq", "rejHigh", "rej", "hop", "hopLow", "rejLow", "ow",
        "ru", "rv", "rc", "rp", "ndA", "ndB", "mid1", "mid2", "nar", "d1", "d2", "d4", "rw",
    ];
    let unary = [
        "val", "load", "ens", "rhsp", "rhst", "eqreq", "rej", "ow", "ru", "rv", "rc", "rp", "d1",
        "d2", "d4", "rw", "hop",
    ];
    let mut inputs = ["nd{}()", "halt{}()"]
        .map(|program| (program.to_owned(), term(&definition, program)))
        .to_vec();
    for name in unary {
        for argument in [int(5), int(-1), int(0), A.to_owned()] {
            let program = format!("{name}{{}}({argument})");
            inputs.push((program.clone(), term(&definition, &program)));
        }
    }
    let rule_a = crate::substitution::Substitution::from([(
        Variable::new("A", Sort::simple("SortInt")),
        Term::variable(Variable::new("Rule#A", Sort::simple("SortInt"))),
    )]);
    for name in ["hop", "rej", "ow", "d1"] {
        let program = format!("{name}{{}}({A})");
        let renamed = crate::substitution::substitute(&term(&definition, &program), &rule_a);
        inputs.push((format!("{name}(Rule#A)"), renamed));
    }
    let mut recorded = 0;
    for (program, subject) in &inputs {
        let initial = Pattern {
            term: subject.clone(),
            constraints: Vec::new(),
        };
        for mode in [ExecutionMode::All, ExecutionMode::Any] {
            for result_modality in [ResultModality::PathSet, ResultModality::StateSet] {
                let options = ExecutionOptions {
                    mode,
                    result_modality,
                    max_work: Some(200),
                    max_depth: 200,
                    max_breadth: Some(16),
                    collect_offered: true,
                    ..collecting()
                };
                let run = |conditions: bool| {
                    let before = measure::snapshot();
                    let options = ExecutionOptions {
                        collect_conditions: conditions
                            .then(|| ConditionCollection::new(rules.iter().copied())),
                        ..options.clone()
                    };
                    let result = execute(&definition, initial.clone(), options);
                    (result, measure::snapshot().delta(&before))
                };
                let context = format!("{program} under {mode:?} {result_modality:?}");
                let (mut on, on_counters) = run(true);
                let (again, _) = run(true);
                assert_eq!(on, again, "{context}: two runs record alike");
                let (off, off_counters) = run(false);
                let records = on.coverage.as_mut().unwrap().conditions.take();
                let records = records.expect("conditions were asked for");
                recorded += records.iter().map(|rule| rule.records.len()).sum::<usize>();
                assert_eq!(off.coverage.as_ref().unwrap().conditions, None, "{context}");
                assert_eq!(on, off, "{context}: conditions on, then off");
                let differing = on_counters
                    .iter()
                    .zip(off_counters.iter())
                    .filter(|((_, on), (_, off))| on != off)
                    .collect::<Vec<_>>();
                assert!(differing.is_empty(), "{context}: counters {differing:?}");
            }
        }
    }
    assert!(recorded > 0, "some run records a condition entry");
}

/// A [`crate::coverage::Selection`] offers exactly the candidates its site never took: after the
/// candidate the site stopped at, in its group and the later ones, the one it gave back, and
/// none that the site's filter excludes.
#[test]
fn a_selection_offers_the_candidates_its_site_never_took() {
    use std::{collections::BTreeMap, sync::Arc};

    use crate::coverage::{Candidate, Selection, by_priority, every, offer_all};

    struct Axiom(&'static str);
    impl Candidate for Axiom {
        fn coverage_id(&self) -> &str {
            self.0
        }
    }
    let groups = BTreeMap::from([
        (10, vec![Arc::new(Axiom("a1")), Arc::new(Axiom("a2"))]),
        (20, vec![Arc::new(Axiom("b1")), Arc::new(Axiom("skip"))]),
        (30, vec![Arc::new(Axiom("c1"))]),
    ]);
    let not_skipped = |axiom: &Axiom| axiom.0 != "skip";
    let offered = |site: &dyn Fn()| {
        let ((), coverage) = collect_offering(true, site);
        coverage.offered.unwrap().into_iter().collect::<Vec<_>>()
    };
    // Stops after taking `a1`: `a2` and every later candidate are offered, `skip` is not.
    assert_eq!(
        offered(&|| {
            let selection = Selection::new(by_priority(&groups), not_skipped, |_| true);
            let (_, mut group) = selection.groups().next().unwrap();
            assert_eq!(group.next().unwrap().0, "a1");
        }),
        ["a2", "b1", "c1"]
    );
    // Exhausts the first group, takes `b1` and gives it back: `b1` and `c1` are offered.
    assert_eq!(
        offered(&|| {
            let selection = Selection::new(by_priority(&groups), not_skipped, |_| true);
            let mut groups = selection.groups();
            let (_, first) = groups.next().unwrap();
            assert_eq!(first.map(|axiom| axiom.0).collect::<Vec<_>>(), ["a1", "a2"]);
            let (_, mut second) = groups.next().unwrap();
            assert_eq!(second.next().unwrap().0, "b1");
            assert!(second.is_exhausted());
            selection.give_back();
        }),
        ["b1", "c1"]
    );
    // Takes every candidate: nothing is offered; a probe that does not match offers nothing.
    assert!(
        offered(&|| {
            let selection = Selection::new(by_priority(&groups), every, |_| true);
            for (_, group) in selection.groups() {
                group.for_each(drop);
            }
        })
        .is_empty()
    );
    assert_eq!(
        offered(&|| offer_all(by_priority(&groups), every, |axiom: &Axiom| axiom.0 != "a2")),
        ["a1", "b1", "c1", "skip"]
    );
    // Without an offering collection no probe runs.
    let probed = std::cell::Cell::new(false);
    offer_all(by_priority(&groups), every, |_: &Axiom| {
        probed.set(true);
        true
    });
    assert!(!probed.get());
}

/// Every site of the backend that selects candidates by priority group
/// (`rule::applicable_groups`, `rule::applicable_rewrite_groups`,
/// `BackendDefinition::predicate_equations_for`) or scans a group (`scan::scan_group`) takes its
/// candidates from a `coverage::Selection` or offers them with `coverage::offer_all` in the same
/// function, so that a site that stops early offers what it never tried. The sites that are not
/// part of a run are listed with the reason.
#[test]
fn every_priority_group_selection_offers_what_it_never_tries() {
    use std::path::Path;

    /// Functions that select by priority group outside every run, or that define the selection.
    const OUTSIDE_RUNS: &[(&str, &str)] = &[
        // The definitions of the selections themselves.
        ("rule.rs", "applicable_groups"),
        ("rule.rs", "applicable_rewrite_groups"),
        ("definition.rs", "predicate_equations_for"),
        // Reads the depth of the left-hand sides of a connective's equations; tries none.
        ("simplify.rs", "written_predicate"),
        ("simplify/scan.rs", "scan_group"),
        // The load-time confluence check, which no run's coverage includes.
        ("confluence/join.rs", "*"),
        // The data judgement's ground-instance search (`data_term::DataHeads`), an analysis of
        // the definition that no run's coverage includes: it asks whether an application is
        // stuck, and applies nothing.
        ("data_term/instance.rs", "stuck"),
        // The data heads' H3 (`data_term`): whether a ceil equation is offered at a head's index
        // at all, read once per definition; it tries none. The check sits in the body
        // `data_head_names` runs under `open_point::marking_functional_axiom`.
        ("data_term.rs", "data_head_names_marked"),
        // Source-summary admission reads every offered equation to derive a query
        // interpretation. It executes none and must not fabricate rule coverage.
        ("smt/summary.rs", "compile"),
        // The solver's domain lemmas read the conditional ceil equations at an application as
        // facts of the query (GAP K15); they apply none and must not fabricate rule coverage.
        ("definedness.rs", "conditional_ceil_lemmas"),
        // The solver prelude's equated constructor terms read the first group of each
        // function's equations once per definition, to learn which ground constructor terms an
        // unconditioned equation equates with a function's value; they apply none and must not
        // fabricate rule coverage.
        ("smt.rs", "equated_constructor_terms"),
        // The former lazy step, a differential-test oracle compiled only in tests.
        ("rewrite/step.rs", "rewrite_step_all_first_group_for_tests"),
    ];
    const CALLS: &[&str] = &[
        "applicable_groups(",
        "applicable_rewrite_groups(",
        "predicate_equations_for(",
        "scan_group(",
    ];

    fn sources(directory: &Path, root: &Path, into: &mut Vec<(String, String)>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                if path.file_name().is_some_and(|name| name != "tests") {
                    sources(&path, root, into);
                }
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let relative = path
                    .strip_prefix(root)
                    .unwrap()
                    .to_string_lossy()
                    .into_owned();
                into.push((relative, std::fs::read_to_string(&path).unwrap()));
            }
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    sources(&root, &root, &mut files);

    let mut sites = 0;
    let mut missing = Vec::new();
    for (file, text) in &files {
        let lines = text.lines().collect::<Vec<_>>();
        // A file's test module ends its production code.
        let test_module = lines
            .iter()
            .position(|line| line.starts_with("mod tests {"))
            .unwrap_or(lines.len());
        for (number, line) in lines[..test_module].iter().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            if !CALLS.iter().any(|call| code.contains(call)) || code.contains("fn ") {
                continue;
            }
            // The enclosing function: the nearest line above that opens one, and the line
            // closing it at the same indentation.
            let start = (0..=number)
                .rev()
                .find(|&index| {
                    let trimmed = lines[index].trim_start();
                    trimmed.starts_with("fn ")
                        || trimmed.starts_with("pub fn ")
                        || trimmed.starts_with("pub(crate) fn ")
                        || trimmed.starts_with("pub(super) fn ")
                })
                .unwrap_or_else(|| panic!("{file}:{}: no enclosing function", number + 1));
            let indent = lines[start].len() - lines[start].trim_start().len();
            let close = format!("{}}}", " ".repeat(indent));
            let finish = (number..lines.len())
                .find(|&index| lines[index] == close)
                .unwrap_or(lines.len());
            let name = lines[start]
                .trim_start()
                .split("fn ")
                .nth(1)
                .unwrap()
                .split(['(', '<'])
                .next()
                .unwrap()
                .to_owned();
            if OUTSIDE_RUNS.iter().any(|(outside, function)| {
                outside == file && (*function == "*" || *function == name)
            }) {
                continue;
            }
            sites += 1;
            let body = lines[start..finish].join("\n");
            if !body.contains("Selection::new(") && !body.contains("offer_all(") {
                missing.push(format!("{file}:{} in {name}", number + 1));
            }
        }
    }
    assert!(
        missing.is_empty(),
        "a priority group selection that offers nothing: {missing:?}"
    );
    // The sites: the term scans, the ceil and predicate scans, the `\top` lemmas, the
    // definedness analysis, the two deferred decisions, the three rewrite steps and the
    // re-selection of the lower groups.
    eprintln!("{sites} priority group selections in runs");
    assert!(sites >= 12, "{sites} sites found");
}

/// A definition for the equation edges (`RunCoverage::equation_edges`): `ef(X) = eg(X)`, whose
/// right-hand side calls `eg`; `eg(X) = X requires eh(X) >=Int 0`, whose `requires` calls `eh`;
/// `eh(X) = X`; and `eu(X) = X`, applied only where a rewrite rule's right-hand side calls it.
/// `start(A) => mid(A)` applies no equation, `mid(A) => two(ef(A), ef(A +Int 1))` evaluates two
/// instances of `ef`, and `two(B, C) => val(eu(B))` applies `eu` after them, at the top level.
fn edge_definition() -> BackendDefinition {
    let zero = int(0);
    let one = int(1);
    let axioms = [
        equation("eF", "ef", "SortInt{}", &format!("eg{{}}({X})"), "", ""),
        equation(
            "eG",
            "eg",
            "SortInt{}",
            X,
            &format!("geInt{{}}(eh{{}}({X}), {zero})"),
            "",
        ),
        equation("eH", "eh", "SortInt{}", X, "", ""),
        equation("eU", "eu", "SortInt{}", X, "", ""),
        rule(
            "go",
            &format!("start{{}}({A})"),
            &format!("mid{{}}({A})"),
            "",
            "",
            "",
        ),
        rule(
            "work",
            &format!("mid{{}}({A})"),
            &format!("two{{}}(ef{{}}({A}), ef{{}}(plus{{}}({A}, {one})))"),
            "",
            "",
            "",
        ),
        rule(
            "fin",
            "two{}(B:SortInt{}, C:SortInt{})",
            "val{}(eu{}(B:SortInt{}))",
            "",
            "",
            "",
        ),
    ];
    let source = format!(
        r#"[]
        module MAIN
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            sort SortS{{}} []
            hooked-symbol plus{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
            hooked-symbol geInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.ge"), smt-hook{{}}(">=")]
            symbol start{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol mid{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol val{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol two{{}}(SortInt{{}}, SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol ef{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
            symbol eg{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
            symbol eh{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
            symbol eu{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
            {axioms}
        endmodule []"#,
        axioms = axioms.join("\n"),
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

fn edges(pairs: &[(&str, &str)]) -> BTreeSet<(String, String)> {
    pairs
        .iter()
        .map(|(parent, child)| ((*parent).to_owned(), (*child).to_owned()))
        .collect()
}

/// Each equation application's parent is the equation whose right-hand side or `requires` the
/// run was evaluating: `eF`'s right-hand side applies `eG`, and `eG`'s `requires` applies `eH`.
/// The two instances of `ef` give each edge once. `eU`, applied after a rewrite step at the top
/// level of a rule's right-hand side, is applied with no parent: no scope of the earlier
/// equations is still open. Collecting changes nothing else (`covered`).
#[test]
fn an_equation_application_records_its_parent_equation_once() {
    let definition = edge_definition();
    let program = format!("start{{}}({})", int(1));
    let (result, coverage) = covered(&definition, &program);
    assert_eq!(
        result.leaves[0].pattern.term,
        term(&definition, &format!("val{{}}({})", int(1)))
    );
    assert_eq!(
        coverage.applied,
        ids(&["go", "work", "fin", "eF", "eG", "eH", "eU"]),
        "{program}: applied"
    );
    assert_eq!(
        coverage.equation_edges,
        edges(&[("eF", "eG"), ("eG", "eH")]),
        "{program}: equation edges"
    );
    assert_eq!(
        coverage.applied_counts, None,
        "{program}: the counts were not asked for"
    );
}

/// A run that applies no equation records no edge. Contrast, differing only in the equations
/// the run applies: from `mid(1)` the run applies `eF`, `eG` and `eH` nested and records both
/// edges, while from `two(1, 2)` it applies only `eU`, at the top level, and records none.
#[test]
fn a_run_without_nested_equations_records_no_edge() {
    let definition = edge_definition();
    let (_, plain) = covered(&definition, &format!("val{{}}({})", int(1)));
    assert!(plain.applied.is_empty());
    assert!(plain.equation_edges.is_empty());
    let (_, top) = covered(&definition, &format!("two{{}}({}, {})", int(1), int(2)));
    assert_eq!(top.applied, ids(&["fin", "eU"]));
    assert!(top.equation_edges.is_empty());
    let (_, nested) = covered(&definition, &format!("mid{{}}({})", int(1)));
    assert_eq!(nested.equation_edges, edges(&[("eF", "eG"), ("eG", "eH")]));
}

/// The work of a stored evaluation: `top` applied with no parent of its own, and `deep` applied
/// under `mid`'s scope.
fn stored_evaluation() {
    note_applied("top");
    let _mid = EquationScope::open("mid").expect("a collection is open");
    note_applied("deep");
}

/// A collection opened inside another one is work of the evaluation the outer one is in: an
/// application it reports with no parent of its own becomes a child of the outer scope's
/// equation when it closes, and its own edges are kept. Contrast, differing only in the outer
/// scope: with none open, `top` is a root and no edge names it.
#[test]
fn a_nested_collection_gives_its_parentless_applications_the_outer_scope() {
    let ((), under) = collect(|| {
        let _outer = EquationScope::open("outer").expect("a collection is open");
        let ((), inner) = collect(stored_evaluation);
        assert_eq!(inner.equation_edges, edges(&[("mid", "deep")]));
        assert_eq!(inner.roots, ids(&["top"]));
    });
    assert_eq!(
        under.equation_edges,
        edges(&[("outer", "top"), ("mid", "deep")])
    );
    assert!(under.roots.is_empty());
    let (_, bare) = collect(|| collect(stored_evaluation));
    assert_eq!(bare.equation_edges, edges(&[("mid", "deep")]));
    assert_eq!(bare.roots, ids(&["top"]));
}

/// A stored coverage reported again (`replay`) keeps its own edges and gives the applications it
/// reported with no parent the scope open where it is replayed, here a coverage collected
/// apart from the run (`suspend`). Contrast, differing only in that scope: replayed with none
/// open, `top` stays a root.
#[test]
fn a_replayed_coverage_gives_its_parentless_applications_the_scope_it_is_replayed_under() {
    let ((), stored) = suspend(|| collect(stored_evaluation));
    assert_eq!(stored.equation_edges, edges(&[("mid", "deep")]));
    assert_eq!(stored.roots, ids(&["top"]));
    let ((), under) = collect(|| {
        let _outer = EquationScope::open("outer").expect("a collection is open");
        replay(&stored);
    });
    assert_eq!(under.applied, ids(&["top", "deep"]));
    assert_eq!(
        under.equation_edges,
        edges(&[("outer", "top"), ("mid", "deep")])
    );
    let ((), bare) = collect(|| replay(&stored));
    assert_eq!(bare.equation_edges, edges(&[("mid", "deep")]));
    assert_eq!(bare.roots, ids(&["top"]));
}

/// A served evaluation (`note_served`) makes its equation a child of the scope open at the serve
/// where the collection holds the equation applied, and leaves `applied` and its counts alone.
/// Contrast, differing only in the cause: an equation the collection does not hold applied gets
/// no edge, so no edge names a child the collection lacks.
#[test]
fn a_served_equation_becomes_a_child_of_the_scope_open_at_the_serve() {
    let ((), held) = collect_recording(false, true, false, None, None, || {
        note_applied("served");
        let _outer = EquationScope::open("outer").expect("a collection is open");
        note_served("served");
    });
    assert_eq!(held.equation_edges, edges(&[("outer", "served")]));
    assert_eq!(held.applied_counts.expect("counted")["served"], 1);
    let ((), unheld) = collect(|| {
        let _outer = EquationScope::open("outer").expect("a collection is open");
        note_served("served");
    });
    assert!(unheld.applied.is_empty());
    assert!(unheld.equation_edges.is_empty());
}

/// `collect_tie` captures axioms matched/applied (including unconditional `note_applied` siblings)
/// and symbols whose definedness was trusted into `tie_matched` and `definedness_trusted` without
/// polluting `applied` or `matched`; `suspend` isolates both channels completely.
#[test]
fn collect_tie_captures_speculative_axioms_and_definedness_without_polluting_applied() {
    use crate::coverage::{
        collect_tie, note_applied, note_definedness_trusted, note_matched, note_tie_matched,
    };

    let ((), cov) = collect_telemetry(|| {
        note_applied("main_eq");
        let ((), tie_ids, def_syms) = collect_tie(|| {
            note_matched("cond_sibling");
            note_applied("uncond_sibling");
            note_definedness_trusted("LbltotalFn");
            suspend(|| {
                note_applied("suspended_eq");
                note_matched("suspended_cond");
                note_tie_matched("suspended_tie");
                note_definedness_trusted("LblsuspendedSym");
            });
        });
        assert_eq!(tie_ids, vec!["cond_sibling", "uncond_sibling"]);
        assert_eq!(def_syms, vec!["LbltotalFn"]);
    });
    assert_eq!(cov.applied, ids(&["main_eq"]));
    assert_eq!(cov.matched, ids(&["main_eq"]));
    assert_eq!(cov.tie_matched, ids(&["cond_sibling", "uncond_sibling"]));
    assert_eq!(cov.definedness_trusted, ids(&["LbltotalFn"]));

    // Calling `collect_tie` inside an outer `suspend` collects nothing.
    let ((), outer) = collect_telemetry(|| {
        suspend(|| {
            let ((), tie_ids, def_syms) = collect_tie(|| {
                note_applied("hidden");
                note_definedness_trusted("Lblhidden");
            });
            assert!(tie_ids.is_empty());
            assert!(def_syms.is_empty());
        });
    });
    assert!(outer.tie_matched.is_empty());
    assert!(outer.definedness_trusted.is_empty());
    // Without the telemetry the speculative check is suspended, as before the telemetry existed:
    // nothing it reports reaches the collection, and it captures nothing.
    let ((), plain) = collect(|| {
        let ((), tie_ids, def_syms) = collect_tie(|| {
            note_matched("cond_sibling");
            note_applied("uncond_sibling");
            note_definedness_trusted("LbltotalFn");
        });
        assert!(tie_ids.is_empty());
        assert!(def_syms.is_empty());
        note_tie_matched("direct_tie");
        note_definedness_trusted("LbldirectSym");
    });
    assert!(plain.applied.is_empty(), "{plain:?}");
    assert!(plain.matched.is_empty(), "{plain:?}");
    assert!(plain.tie_matched.is_empty(), "{plain:?}");
    assert!(plain.definedness_trusted.is_empty(), "{plain:?}");
}

/// A solver keeps its prelude's telemetry only when built under it; one built without it,
/// answering a collection under the telemetry, marks that telemetry incomplete, so no prune rests
/// on it.
#[cfg(feature = "z3")]
#[test]
fn a_solver_built_without_prelude_telemetry_marks_a_telemetry_run_incomplete() {
    use crate::coverage::{telemetry_complete, with_prune_telemetry};
    let source = r#"
        []
        module TEST
            sort S{} []
            symbol a{}() : S{} [constructor{}(), functional{}()]
        endmodule []
    "#;
    let parsed = parse_definition(source).unwrap();
    let def = BackendDefinition::internalize(&parsed, "TEST").unwrap();
    let plain = crate::smt::Z3Solver::new(&def).expect("Z3 should initialize");
    assert!(!plain.has_prelude_telemetry());
    let built = with_prune_telemetry(true, || crate::smt::Z3Solver::new(&def))
        .expect("Z3 should initialize");
    assert!(built.has_prelude_telemetry());
    let complete = |solver: &crate::smt::Z3Solver| {
        with_prune_telemetry(true, || {
            let ((), _) = collect(|| solver.note_prelude_telemetry());
            telemetry_complete()
        })
    };
    assert!(!complete(&plain));
    assert!(complete(&built));
    // Outside the telemetry, the solver's answers note nothing either way.
    let ((), untold) = collect(|| plain.note_prelude_telemetry());
    assert!(untold.tie_matched.is_empty());
}

/// `Term::ceil_free()` records non-constructor `total`/`functional` symbols into
/// `definedness_trusted` while leaving pure constructors unrecorded, and `execute` records
/// irreducible non-constructor symbols appearing in final leaves.
#[test]
fn definedness_trusted_captures_total_functions_and_final_leaf_non_constructors() {
    let source = r#"
        []
        module TEST
            sort S{} []
            symbol a{}() : S{} [constructor{}(), functional{}()]
            symbol b{}() : S{} [constructor{}(), functional{}()]
            symbol totalFn{}(S{}) : S{} [function{}(), total{}()]
            symbol partialFn{}(S{}) : S{} [function{}()]

            axiom{} \rewrites{S{}}(a{}(), partialFn{}(a{}())) [UNIQUE'Unds'ID{}("r1")]
        endmodule []
    "#;
    let parsed = parse_definition(source).unwrap();
    let def = BackendDefinition::internalize(&parsed, "TEST").unwrap();

    // `Term::ceil_free()` on `a()` (constructor) records nothing; on `totalFn(a())` records `totalFn`.
    let a = def
        .internalize_pattern(&parse_pattern("a{}()").unwrap(), &[])
        .unwrap();
    let total_a = def
        .internalize_pattern(&parse_pattern("totalFn{}(a{}())").unwrap(), &[])
        .unwrap();
    let ((), cov_ctor) = collect_telemetry(|| {
        assert!(a.term.ceil_free());
    });
    assert!(cov_ctor.definedness_trusted.is_empty());
    let ((), cov_total) = collect_telemetry(|| {
        assert!(total_a.term.ceil_free());
    });
    assert_eq!(cov_total.definedness_trusted, ids(&["totalFn"]));

    // Executing `a()` -> `partialFn(a())` leaves irreducible non-constructor `partialFn` in the
    // final leaf, which must be recorded in `definedness_trusted`.
    let result = execute(
        &def,
        a.clone(),
        ExecutionOptions {
            collect_prune_telemetry: true,
            ..collecting()
        },
    );
    let cov = result.coverage.expect("coverage collected");
    assert!(cov.prune_telemetry, "the run asked for the telemetry");
    assert!(
        cov.definedness_trusted.contains("partialFn"),
        "expected partialFn in definedness_trusted, got {:?}",
        cov.definedness_trusted
    );
    assert!(
        !cov.definedness_trusted.contains("a"),
        "pure constructor `a` should not be in definedness_trusted: {:?}",
        cov.definedness_trusted
    );

    // A run that does not ask records none of it, and says so.
    let plain = execute(&def, a, collecting());
    let plain = plain.coverage.expect("coverage collected");
    assert!(!plain.prune_telemetry);
    assert!(plain.definedness_trusted.is_empty(), "{plain:?}");
    assert!(plain.tie_matched.is_empty(), "{plain:?}");
}

#[test]
fn telemetry_capture_isolates_suspend_and_lacking_ceil_free_records_definedness() {
    use crate::coverage::{
        TelemetryCapture, note_definedness_trusted, note_tie_matched, suspend,
    };

    // 1. TelemetryCapture mirrors tie_matched and definedness_trusted alongside the outer sink
    //    and isolates across `suspend`.
    let (captured, outer) = collect_telemetry(|| {
        let cap = TelemetryCapture::start();
        note_tie_matched("ax-outer");
        note_definedness_trusted("fnA");
        suspend(|| {
            // Suspended work must not leak into either `cap` or `outer`.
            note_tie_matched("ax-hidden");
            note_definedness_trusted("fnHidden");
        });
        note_tie_matched("ax-after");
        cap.finish()
    });
    assert!(captured.0, "capture ran under active coverage");
    assert_eq!(
        captured.1.into_iter().collect::<BTreeSet<_>>(),
        ids(&["ax-outer", "ax-after"])
    );
    assert_eq!(
        captured.2.into_iter().collect::<BTreeSet<_>>(),
        ids(&["fnA"])
    );
    assert_eq!(outer.tie_matched, ids(&["ax-outer", "ax-after"]));
    assert_eq!(outer.definedness_trusted, ids(&["fnA"]));

    // 2. `children_lacking(..., Flag::CeilFree)` records `definedness_trusted` for
    //    `ceil_free_uses_computed` children it skips.
    let source = r#"
        []
        module TEST
            sort S{} []
            symbol a{}() : S{} [constructor{}(), functional{}()]
            symbol pair{}(S{}, S{}) : S{} [constructor{}(), functional{}()]
            symbol totalFn{}(S{}) : S{} [function{}(), total{}()]
        endmodule []
    "#;
    let parsed = parse_definition(source).unwrap();
    let def = BackendDefinition::internalize(&parsed, "TEST").unwrap();
    let pair_term = def
        .internalize_pattern(&parse_pattern("pair{}(a{}(), totalFn{}(a{}()))").unwrap(), &[])
        .unwrap()
        .term;
    let (lacking_empty, cov_lacking) = collect_telemetry(|| {
        crate::term::children_lacking(pair_term.kind(), crate::term::items::Flag::CeilFree)
            .is_empty()
    });
    assert!(lacking_empty, "pair(a(), totalFn(a())) is ceil-free");
    assert_eq!(
        cov_lacking.definedness_trusted,
        ids(&["totalFn"]),
        "skipping ceil-free computed child must record totalFn in definedness_trusted"
    );
}

#[test]
fn telemetry_log_marker_fails_closed_preserves_boundary_and_receives_batch_replays() {
    use crate::coverage::{
        note_definedness_trusted, note_definedness_trusted_many, note_tie_matched,
        note_tie_matched_many, telemetry_log_enter, telemetry_log_leave, telemetry_marker,
        telemetry_since,
    };

    let ((), cov) = collect_telemetry(|| {
        // 1. P3-C1: Before `telemetry_log_enter`, `telemetry_marker` must fail closed (`open = false`)
        //    so an `UnspecifiedValues` record begun outside the log scope is never served under
        //    active coverage.
        let before_log = telemetry_marker();
        telemetry_log_enter();
        note_tie_matched("ax-1");
        let (ok_before, _, _) = telemetry_since(before_log);
        assert!(
            !ok_before,
            "marker taken before telemetry_log_enter must fail closed"
        );

        // 2. P3-H1: Adjacent deduplication must never suppress the first event after a
        //    `telemetry_marker()` boundary even when it repeats the last logged id/symbol.
        note_tie_matched("ax-repeat");
        note_definedness_trusted("symRepeat");
        let boundary = telemetry_marker();
        note_tie_matched("ax-repeat");
        note_definedness_trusted("symRepeat");
        let (ok_boundary, ties, defs) = telemetry_since(boundary);
        assert!(ok_boundary);
        assert_eq!(ties, vec!["ax-repeat".to_owned()]);
        assert_eq!(defs, vec!["symRepeat".to_owned()]);

        // 3. P3-H2: Batch replay helpers (`note_tie_matched_many`, `note_definedness_trusted_many`,
        //    `replay`) must feed `TELEMETRY_LOG` even when `TELEMETRY_CAPTURING` is false.
        let batch_marker = telemetry_marker();
        note_tie_matched_many(&["ax-batch".to_owned()]);
        note_definedness_trusted_many(&["symBatch".to_owned()]);
        let mut stored = RunCoverage::default();
        stored.tie_matched.insert("ax-replayed".to_owned());
        stored.definedness_trusted.insert("symReplayed".to_owned());
        replay(&stored);
        let (ok_batch, batch_ties, batch_defs) = telemetry_since(batch_marker);
        assert!(ok_batch);
        assert_eq!(
            batch_ties,
            vec!["ax-batch".to_owned(), "ax-replayed".to_owned()]
        );
        assert_eq!(
            batch_defs,
            vec!["symBatch".to_owned(), "symReplayed".to_owned()]
        );

        telemetry_log_leave();
    });
    assert!(cov.tie_matched.contains("ax-repeat"));
    assert!(cov.tie_matched.contains("ax-batch"));
    assert!(cov.tie_matched.contains("ax-replayed"));
    assert!(cov.definedness_trusted.contains("symRepeat"));
    assert!(cov.definedness_trusted.contains("symBatch"));
    assert!(cov.definedness_trusted.contains("symReplayed"));
}

#[test]
fn load_analysis_diff_rejects_strengthening_non_functions_and_smt_lemma_edits() {
    // 1. P4-C1: Monotone weakening `Total -> Partial` is allowed (returns `Some({"f"})`),
    //    whereas strengthening `Partial -> Total` MUST fail closed (`None`).
    let total_src = r#"
        []
        module TEST
            sort S{} []
            symbol a{}() : S{} [constructor{}(), functional{}()]
            symbol f{}(S{}) : S{} [function{}(), total{}()]
        endmodule []
    "#;
    let partial_src = r#"
        []
        module TEST
            sort S{} []
            symbol a{}() : S{} [constructor{}(), functional{}()]
            symbol f{}(S{}) : S{} [function{}()]
        endmodule []
    "#;
    let def_total = BackendDefinition::internalize(&parse_definition(total_src).unwrap(), "TEST")
        .unwrap();
    let def_partial =
        BackendDefinition::internalize(&parse_definition(partial_src).unwrap(), "TEST").unwrap();
    assert_eq!(
        def_total.load_analysis_diff(&def_partial),
        Some(ids(&["f"])),
        "monotone Total -> Partial weakening on Function must be eligible with f withdrawn"
    );
    assert_eq!(
        def_partial.load_analysis_diff(&def_total),
        None,
        "strengthening Partial -> Total must fail closed"
    );

    // 2. P4-H2: Editing a `[smt-lemma]` equation in `function_theory` must fail closed.
    let smt_a = r#"
        []
        module TEST
            sort S{} []
            symbol a{}() : S{} [constructor{}(), functional{}()]
            symbol b{}() : S{} [constructor{}(), functional{}()]
            symbol f{}(S{}) : S{} [function{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \and{R}(\in{S{}, R}(X0:S{}, X:S{}), \top{R}())),
                \equals{S{}, R}(f{}(X0:S{}), \and{S{}}(a{}(), \top{S{}}()))
            ) [label{}("lem"), smt-lemma{}()]
        endmodule []
    "#;
    let smt_b = smt_a.replace("a{}(), \\top", "b{}(), \\top");
    let def_smt_a =
        BackendDefinition::internalize(&parse_definition(smt_a).unwrap(), "TEST").unwrap();
    let def_smt_b =
        BackendDefinition::internalize(&parse_definition(&smt_b).unwrap(), "TEST").unwrap();
    assert_eq!(
        def_smt_a.load_analysis_diff(&def_smt_b),
        None,
        "mutating a function_theory [smt-lemma] equation must fail closed"
    );
}
