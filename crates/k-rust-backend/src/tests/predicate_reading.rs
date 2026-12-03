//! A definition's axioms are read as predicates only where they are predicate-shaped.
//!
//! An `\equals` of two terms is their equality; an `\equals` of two predicates (patterns that are
//! all of their sort or empty) is their `\iff`; and `\equals{Bool, R}(P, true)` in a frontend's
//! condition slot (an equation's `requires`, the conjunct a side's root `\and` holds beside the
//! author's pattern), with `P` a connective, is the encoding of "`P` holds", read as `P`. Any
//! other `\equals` has an operand that is a matching-logic connective over terms, which denotes
//! a set of values the backend does not represent, a term read as a predicate means `t = true`,
//! which states something only of a Boolean term, and a connective over terms conjoined to a term
//! is a set of values, not a condition. Such axioms are refused when the definition loads, naming
//! the axiom, rather than read with a meaning they do not have.

use k_rust_kore::kore::parser::parse_definition;

use crate::{
    definition::{BackendDefinition, DefinitionError},
    rule::{Predicate, RewriteRule},
};

const HOOKED_BOOL: &str = r#"hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]"#;

fn load(axioms: &str) -> Result<BackendDefinition, DefinitionError> {
    load_with(HOOKED_BOOL, axioms)
}

/// The test definition with `bool` as its declaration of `SortBool`.
fn load_with(bool: &str, axioms: &str) -> Result<BackendDefinition, DefinitionError> {
    let source = format!(
        r#"[] module TEST
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            {bool}
            symbol f{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
            symbol g{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
            symbol p1{{}}(SortInt{{}}) : SortBool{{}} [function{{}}(), total{{}}(), no-evaluators{{}}()]
            symbol p2{{}}(SortInt{{}}) : SortBool{{}} [function{{}}(), total{{}}(), no-evaluators{{}}()]
            {axioms}
        endmodule []"#
    );
    BackendDefinition::internalize(
        &parse_definition(&source).expect("the definition parses"),
        "TEST",
    )
}

const B1: &str = r#"p1{}(X:SortInt{})"#;
const B2: &str = r#"p2{}(X:SortInt{})"#;
const TRUE: &str = r#"\dv{SortBool{}}("true")"#;
const FALSE: &str = r#"\dv{SortBool{}}("false")"#;

fn int(value: i64) -> String {
    format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
}

/// The function equation `f(X) = 1 requires <requires>`, labelled `eq`.
fn equation(requires: &str) -> String {
    equation_with(requires, &int(1))
}

/// The function equation `f(X) = <rhs> requires <requires>`, labelled `eq`.
fn equation_with(requires: &str, rhs: &str) -> String {
    format!(
        r#"axiom{{R}} \implies{{R}}(
            \and{{R}}({requires}, \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, X:SortInt{{}}), \top{{R}}())),
            \equals{{SortInt{{}}, R}}(f{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())))
            [label{{}}("eq")]"#
    )
}

/// The only equation of `f`.
fn equation_of_f(definition: &BackendDefinition) -> &RewriteRule {
    let mut equations = definition
        .function_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten();
    let equation = equations.next().expect("f has an equation");
    assert!(equations.next().is_none(), "f has one equation");
    equation
}

fn assert_refused_naming_the_axiom(requires: &str) {
    let error = load(&equation(requires)).expect_err(requires);
    assert!(
        matches!(&error, DefinitionError::AxiomReadsTermAsPredicate { axiom, sentence }
            if axiom.as_deref() == Some("eq") && sentence.0.as_ref() == "TEST"),
        "{requires}: {error:?}"
    );
    let text = error.to_string();
    assert!(text.contains("Axiom eq"), "{text}");
    assert!(text.contains("module TEST"), "{text}");
}

/// `B1 /\ B2 = false` of two Boolean terms is "their intersection is {false}", not the `\iff` of
/// `B1 = true /\ B2 = true` and `false = true`.
#[test]
fn an_equality_of_a_boolean_conjunction_and_false_is_refused() {
    assert_refused_naming_the_axiom(&format!(
        r#"\equals{{SortBool{{}}, R}}(\and{{SortBool{{}}}}({B1}, {B2}), {FALSE})"#
    ));
}

/// `X = 1 \/ 2` states that `{X}` is the set `{1, 2}`, which no value satisfies.
#[test]
fn an_equality_of_a_term_and_a_disjunction_of_terms_is_refused() {
    assert_refused_naming_the_axiom(&format!(
        r#"\equals{{SortInt{{}}, R}}(X:SortInt{{}}, \or{{SortInt{{}}}}({}, {}))"#,
        int(1),
        int(2)
    ));
}

/// The encoding of a condition `B1 #Or B2` at the root of the `requires` is read as the
/// disjunction: the `\iff` of the disjunction of the Boolean terms and `true`.
#[test]
fn the_encoding_of_a_disjunction_at_the_condition_root_is_read_as_the_disjunction() {
    let definition = load(&equation(&format!(
        r#"\equals{{SortBool{{}}, R}}(\or{{SortBool{{}}}}({B1}, {B2}), {TRUE})"#
    )))
    .expect("the encoding loads");
    let requires = equation_of_f(&definition)
        .requires
        .iter()
        .collect::<Vec<_>>();
    let [Predicate::Iff(disjunction, holds)] = requires.as_slice() else {
        panic!("{requires:?}");
    };
    assert!(
        matches!(disjunction.as_ref(), Predicate::Or(operands)
            if operands.len() == 2
                && operands.iter().all(|operand| matches!(operand, Predicate::Term(_)))),
        "{disjunction:?}"
    );
    assert!(matches!(holds.as_ref(), Predicate::Term(_)), "{holds:?}");
}

/// Below the encoding's root its operand is read as written, so an author's
/// `{(B1 #Or B2) #Equals true}` inside it, whose operand is a set of Boolean values, is refused.
#[test]
fn an_equality_with_a_connective_operand_nested_in_the_encoding_is_refused() {
    assert_refused_naming_the_axiom(&format!(
        r#"\equals{{SortBool{{}}, R}}(\not{{SortBool{{}}}}(
            \equals{{SortBool{{}}, SortBool{{}}}}(\or{{SortBool{{}}}}({B1}, {B2}), {TRUE})), {TRUE})"#
    ));
}

/// An `\equals` of two predicates is their `\iff`.
#[test]
fn an_equality_of_two_predicates_loads() {
    load(&equation(
        r#"\equals{SortBool{}, R}(\top{SortBool{}}(), \ceil{SortInt{}, SortBool{}}(g{}(X:SortInt{})))"#,
    ))
    .expect("an equality of two predicates loads");
}

/// A connective over Int terms beside a right-hand side's term is no predicate: conjoined to the
/// term it is a set of Int values, and its operands would be read as `t = true`.
#[test]
fn a_connective_over_int_terms_beside_a_term_is_refused() {
    for (connective, name) in [
        (
            format!(r#"\iff{{SortInt{{}}}}({}, {})"#, int(1), int(2)),
            "iff",
        ),
        (
            format!(
                r#"\or{{SortInt{{}}}}(\not{{SortInt{{}}}}({}), \not{{SortInt{{}}}}({}))"#,
                int(2),
                int(3)
            ),
            "or",
        ),
    ] {
        let rhs = format!(r#"\and{{SortInt{{}}}}({}, {connective})"#, int(1));
        let error = load(&equation_with(r#"\top{R}()"#, &rhs)).expect_err(&connective);
        assert_term_connective(&error, name, "eq");
    }
}

/// `error` refuses the connective `connective` conjoined to a term in the axiom `axiom`.
fn assert_term_connective(error: &DefinitionError, connective: &str, axiom: &str) {
    assert!(
        matches!(
            error,
            DefinitionError::RulePattern(crate::rule::RulePatternError::TermConnectiveInConjunction {
                connective: refused,
                axiom: Some(refused_axiom),
                sentence: Some(sentence),
            }) if *refused == connective && refused_axiom == axiom && sentence.0.as_ref() == "TEST"
        ),
        "{error:?}"
    );
    let text = error.to_string();
    assert!(text.contains(&format!("\\{connective}")), "{text}");
    assert!(text.contains(&format!("the axiom {axiom}")), "{text}");
    assert!(text.contains("module TEST"), "{text}");
}

/// A connective over Int terms under a term-level `\and` of a rewrite's left-hand side is refused
/// naming its connective and the axiom. Its position is the slot's, but a condition there has no
/// term in a predicate position, so it is conjoined to the left-hand side's term.
#[test]
fn a_connective_over_int_terms_in_a_left_hand_side_is_refused() {
    let error = load(&format!(
        r#"axiom{{}} \rewrites{{SortInt{{}}}}(
            \and{{SortInt{{}}}}(X:SortInt{{}}, \implies{{SortInt{{}}}}({}, {})),
            {}) [label{{}}("rw")]"#,
        int(3),
        int(4),
        int(0)
    ))
    .expect_err("the connective is refused");
    assert_term_connective(&error, "implies", "rw");
}

/// A condition conjoined to a term inside a rewrite's left-hand side (here the argument of `f`)
/// is no condition root, so an `\equals(P, true)` there is an author's equality whose operand
/// `P` is a term position, and is refused.
#[test]
fn an_encoding_shaped_equality_conjoined_to_a_matched_term_is_refused() {
    let error = load(&format!(
        r#"axiom{{}} \rewrites{{SortInt{{}}}}(
            \and{{SortInt{{}}}}(
                f{{}}(\and{{SortInt{{}}}}(X:SortInt{{}}, \equals{{SortBool{{}}, SortInt{{}}}}(
                    \or{{SortBool{{}}}}({B1}, {B2}), {TRUE}))),
                \top{{SortInt{{}}}}()),
            {}) [label{{}}("rw")]"#,
        int(0)
    ))
    .expect_err("the conjoined equality is refused");
    assert!(
        matches!(&error, DefinitionError::AxiomReadsTermAsPredicate { axiom, .. } if axiom.as_deref() == Some("rw")),
        "{error:?}"
    );
}

/// The predicate simplification `{X #Equals 7} => {(B1 #Or B2) #Equals true}`: its right-hand
/// side's first conjunct is the author's predicate, not the frontend's `ensures` slot, so the
/// encoding-shaped equality there is the author's `{B1, B2} = {true}` and is refused.
#[test]
fn an_encoding_shaped_equality_on_a_predicate_simplification_side_is_refused() {
    let encoded =
        format!(r#"\equals{{SortBool{{}}, Q0}}(\or{{SortBool{{}}}}({B1}, {B2}), {TRUE})"#);
    let seven = format!(r#"\equals{{SortInt{{}}, Q0}}(X:SortInt{{}}, {})"#, int(7));
    for (lhs, rhs) in [
        (
            seven.clone(),
            format!(r#"\and{{Q0}}({encoded}, \top{{Q0}}())"#),
        ),
        (
            encoded.clone(),
            format!(r#"\and{{Q0}}({seven}, \top{{Q0}}())"#),
        ),
    ] {
        let error = load(&format!(
            r#"axiom{{R, Q0}} \implies{{R}}(\top{{R}}(), \equals{{Q0, R}}({lhs}, {rhs}))
                [simplification{{}}(""), label{{}}("lem")]"#
        ))
        .expect_err(&lhs);
        assert!(
            matches!(&error, DefinitionError::AxiomReadsTermAsPredicate { axiom, .. } if axiom.as_deref() == Some("lem")),
            "{lhs} => {rhs}: {error:?}"
        );
    }
}

/// The same encoding in the predicate simplification's `ensures` slot, the last conjunct of its
/// right-hand side, is the frontend's condition and loads.
#[test]
fn the_encoding_in_a_predicate_simplification_ensures_loads() {
    let seven = format!(r#"\equals{{SortInt{{}}, Q0}}(X:SortInt{{}}, {})"#, int(7));
    load(&format!(
        r#"axiom{{R, Q0}} \implies{{R}}(\top{{R}}(), \equals{{Q0, R}}({seven}, \and{{Q0}}({seven},
            \equals{{SortBool{{}}, Q0}}(\or{{SortBool{{}}}}({B1}, {B2}), {TRUE}))))
            [simplification{{}}(""), label{{}}("lem")]"#
    ))
    .expect("the ensures slot's encoding loads");
}

/// The simplification `h(X) => X #And {(B1 #Or B2) #Equals true}`: the conjoined equality is in
/// the author's right-hand side, beside its term, and is refused.
#[test]
fn an_encoding_shaped_equality_conjoined_to_an_equation_right_hand_side_is_refused() {
    let error = load(&format!(
        r#"axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortInt{{}}, R}}(g{{}}(X:SortInt{{}}),
            \and{{SortInt{{}}}}(
                \and{{SortInt{{}}}}(X:SortInt{{}}, \equals{{SortBool{{}}, SortInt{{}}}}(
                    \or{{SortBool{{}}}}({B1}, {B2}), {TRUE})),
                \top{{SortInt{{}}}}())))
            [simplification{{}}(""), label{{}}("lem")]"#
    ))
    .expect_err("the conjoined equality is refused");
    assert!(
        matches!(&error, DefinitionError::AxiomReadsTermAsPredicate { axiom, .. } if axiom.as_deref() == Some("lem")),
        "{error:?}"
    );
}

/// `B #And #Not(true)` in a rewrite's right-hand side is the term-level set `{B} ∩ {false}`, not
/// the condition `not(true = true)`: refused naming the axiom.
#[test]
fn a_boolean_connective_conjoined_to_a_right_hand_side_term_is_refused() {
    let error = load(&format!(
        r#"axiom{{}} \rewrites{{SortBool{{}}}}(
            \and{{SortBool{{}}}}({B1}, \top{{SortBool{{}}}}()),
            \and{{SortBool{{}}}}(
                \and{{SortBool{{}}}}({B1}, \not{{SortBool{{}}}}({TRUE})),
                \top{{SortBool{{}}}}())) [label{{}}("rw")]"#
    ))
    .expect_err("the conjoined negation is refused");
    assert_term_connective(&error, "not", "rw");
}

/// A negation of a configuration in a rewrite's left-hand side keeps its refusal, which names the
/// axiom.
#[test]
fn a_negated_configuration_names_the_axiom() {
    let error = load(
        r#"axiom{} \rewrites{SortInt{}}(
            \and{SortInt{}}(\not{SortInt{}}(f{}(X:SortInt{})), g{}(X:SortInt{})),
            X:SortInt{}) [label{}("rw")]"#,
    )
    .expect_err("the negation is refused");
    assert!(
        matches!(&error, DefinitionError::RulePattern(crate::rule::RulePatternError::NegatedConfiguration {
            axiom,
            sentence,
        }) if axiom.as_deref() == Some("rw") && sentence.0.as_ref() == "TEST"),
        "{error:?}"
    );
    assert!(error.to_string().contains("rewrite rw"), "{error}");
}

/// The frontend's encodings of predicate conditions in a rewrite's `requires` and `ensures`
/// slots (`requires {X #Equals 3} ensures #Ceil(g(X))`, as the pinned frontend writes them) are
/// read as their conditions.
#[test]
fn the_encodings_in_a_rewrite_requires_and_ensures_load_as_their_conditions() {
    let definition = load(&format!(
        r#"axiom{{}} \rewrites{{SortInt{{}}}}(
            \and{{SortInt{{}}}}(f{{}}(X:SortInt{{}}), \equals{{SortBool{{}}, SortInt{{}}}}(
                \equals{{SortInt{{}}, SortBool{{}}}}(X:SortInt{{}}, {}), {TRUE})),
            \and{{SortInt{{}}}}(X:SortInt{{}}, \equals{{SortBool{{}}, SortInt{{}}}}(
                \ceil{{SortInt{{}}, SortBool{{}}}}(g{{}}(X:SortInt{{}})), {TRUE})))
            [label{{}}("rw")]"#,
        int(3)
    ))
    .expect("the slots' encodings load");
    let rule = definition
        .rewrite_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .next()
        .expect("the rewrite is loaded");
    let encodes = |predicates: Vec<&Predicate>, atom: fn(&Predicate) -> bool| {
        matches!(predicates.as_slice(), [Predicate::Iff(condition, holds)]
            if atom(condition) && matches!(holds.as_ref(), Predicate::Term(_)))
    };
    assert!(
        encodes(rule.requires.iter().collect(), |atom| matches!(
            atom,
            Predicate::Equals(..)
        )),
        "{:?}",
        rule.requires
    );
    assert!(
        encodes(rule.ensures.iter().collect(), |atom| matches!(
            atom,
            Predicate::Ceil(_)
        )),
        "{:?}",
        rule.ensures
    );
}

/// A request has no condition slot: an encoding in it is refused as at base, and so is an
/// equality with a connective operand conjoined inside its term, and a connective over terms
/// conjoined to its term.
#[test]
fn a_request_reads_every_predicate_as_written() {
    let definition = load("").expect("the definition loads");
    let refused = |pattern: &str| {
        let pattern =
            k_rust_kore::kore::parser::parse_pattern(pattern).expect("the pattern parses");
        definition
            .admit_unverified(&pattern, &[])
            .internalize_pattern()
            .expect_err("the request is refused")
    };
    for pattern in [
        format!(
            r#"\and{{SortInt{{}}}}(f{{}}(X:SortInt{{}}), \equals{{SortBool{{}}, SortInt{{}}}}(
                \ceil{{SortInt{{}}, SortBool{{}}}}(g{{}}(X:SortInt{{}})), {TRUE}))"#
        ),
        format!(
            r#"f{{}}(\and{{SortInt{{}}}}(X:SortInt{{}}, \equals{{SortBool{{}}, SortInt{{}}}}(
                \and{{SortBool{{}}}}({B1}, {B2}), {FALSE})))"#
        ),
    ] {
        let error = refused(&pattern);
        assert!(
            matches!(
                error,
                DefinitionError::UnstatedDefinedness(
                    crate::definition::UnstatedDefinedness::TermReadAsPredicate
                )
            ),
            "{pattern}: {error:?}"
        );
    }
    let error = refused(&format!(
        r#"\and{{SortBool{{}}}}({B1}, \not{{SortBool{{}}}}({TRUE}))"#
    ));
    assert!(
        matches!(
            &error,
            DefinitionError::RulePattern(
                crate::rule::RulePatternError::TermConnectiveInConjunction {
                    connective: "not",
                    axiom: None,
                    sentence: None,
                }
            )
        ),
        "{error:?}"
    );
}

/// The rewrite of `rw` from `f(X)` to `X`, with the given right-hand side.
fn rewrite_to(rhs: &str) -> String {
    format!(
        r#"axiom{{}} \rewrites{{SortInt{{}}}}(
            \and{{SortInt{{}}}}(f{{}}(X:SortInt{{}}), \top{{SortInt{{}}}}()),
            {rhs}) [label{{}}("rw")]"#
    )
}

/// The only rewrite rule of a loaded definition.
fn rewrite_of(definition: &BackendDefinition) -> &RewriteRule {
    definition
        .rewrite_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .next()
        .expect("the rewrite is loaded")
}

/// pyk's `krule_to_kore` writes a rewrite's right-hand side with two or more `ensures` conjuncts
/// as `\and(R, e1, …, en)`, one condition encoding per argument: each argument after the term is
/// the `ensures` slot, read as its condition (here `not(B1 = B2)` and `B1`).
#[test]
fn a_rewrite_right_hand_side_with_one_argument_per_ensures_conjunct_loads_its_conditions() {
    let not_equal = format!(
        r#"\equals{{SortBool{{}}, SortInt{{}}}}(\not{{SortBool{{}}}}(\equals{{SortBool{{}}, SortBool{{}}}}({B1}, {B2})), {TRUE})"#
    );
    let first = format!(r#"\equals{{SortBool{{}}, SortInt{{}}}}({B1}, {TRUE})"#);
    let definition = load(&rewrite_to(&format!(
        r#"\and{{SortInt{{}}}}(X:SortInt{{}}, {not_equal}, {first})"#
    )))
    .expect("the ensures slot's conditions load");
    let ensures = rewrite_of(&definition).ensures.iter().collect::<Vec<_>>();
    assert!(
        matches!(ensures.as_slice(), [Predicate::Iff(negation, holds), Predicate::Equals(..)]
            if matches!(negation.as_ref(), Predicate::Not(_))
                && matches!(holds.as_ref(), Predicate::Term(_))),
        "{ensures:?}"
    );
}

/// The slot of a right-hand side with one argument per `ensures` conjunct is exactly those
/// arguments: an author's equality with a connective operand there is still refused, and the same
/// three-argument shape is no slot on an equation's right-hand side, which no frontend writes
/// with more than one `ensures` argument.
#[test]
fn the_slot_of_one_argument_per_ensures_conjunct_is_no_wider_than_those_arguments() {
    let not_equal = format!(
        r#"\equals{{SortBool{{}}, SortInt{{}}}}(\not{{SortBool{{}}}}(\equals{{SortBool{{}}, SortBool{{}}}}({B1}, {B2})), {TRUE})"#
    );
    let authored = format!(
        r#"\equals{{SortBool{{}}, SortInt{{}}}}(\and{{SortBool{{}}}}({B1}, {B2}), {FALSE})"#
    );
    let error = load(&rewrite_to(&format!(
        r#"\and{{SortInt{{}}}}(X:SortInt{{}}, {not_equal}, {authored})"#
    )))
    .expect_err("the author's equality is refused");
    assert!(
        matches!(&error, DefinitionError::AxiomReadsTermAsPredicate { axiom, .. } if axiom.as_deref() == Some("rw")),
        "{error:?}"
    );
    let error = load(&equation_with(
        r#"\top{R}()"#,
        &format!(
            r#"\and{{SortInt{{}}}}({}, {not_equal}, {not_equal})"#,
            int(1)
        ),
    ))
    .expect_err("an equation's right-hand side has no such slot");
    assert!(
        matches!(&error, DefinitionError::AxiomReadsTermAsPredicate { axiom, .. } if axiom.as_deref() == Some("eq")),
        "{error:?}"
    );
}

/// pyk's `mlEqualsTrue` writes the condition encoding with `true` on the left; in a rewrite's
/// `requires` slot it is read as its condition, as the other orientation is.
#[test]
fn the_encoding_with_true_on_the_left_in_a_rewrite_requires_loads_as_its_condition() {
    let definition = load(&format!(
        r#"axiom{{}} \rewrites{{SortInt{{}}}}(
            \and{{SortInt{{}}}}(f{{}}(X:SortInt{{}}), \equals{{SortBool{{}}, SortInt{{}}}}(
                {TRUE}, \or{{SortBool{{}}}}({B1}, {B2}))),
            X:SortInt{{}}) [label{{}}("rw")]"#
    ))
    .expect("the encoding loads");
    let requires = rewrite_of(&definition).requires.iter().collect::<Vec<_>>();
    assert!(
        matches!(requires.as_slice(), [Predicate::Iff(holds, disjunction)]
            if matches!(holds.as_ref(), Predicate::Term(_))
                && matches!(disjunction.as_ref(), Predicate::Or(_))),
        "{requires:?}"
    );
}

/// A request that states no term is read as a predicate only when no term stands in a predicate
/// position of it: `\not(true)` and `\implies(true, false)` over Bool are the set `{false}`, and
/// `\not(X ∧ X = true)` is `{false}` where `X` is `true` and all of Bool where it is not; none is
/// a predicate, and each is refused rather than read with its terms as `t = true` (`\bottom`,
/// `\bottom` and `not(X = true)`). A predicate-shaped request is still read as a predicate.
#[test]
fn a_request_with_no_term_and_a_term_in_a_predicate_position_is_refused() {
    let definition = load("").expect("the definition loads");
    let read = |pattern: &str| {
        let pattern =
            k_rust_kore::kore::parser::parse_pattern(pattern).expect("the pattern parses");
        definition
            .admit_unverified(&pattern, &[])
            .internalize_pattern_or_predicate()
            .map(|_| ())
    };
    let x_true = format!(r#"\equals{{SortBool{{}}, SortBool{{}}}}(X:SortBool{{}}, {TRUE})"#);
    for (pattern, connective) in [
        (format!(r#"\not{{SortBool{{}}}}({TRUE})"#), "not"),
        (
            format!(r#"\implies{{SortBool{{}}}}({TRUE}, {FALSE})"#),
            "implies",
        ),
        (
            format!(r#"\not{{SortBool{{}}}}(\and{{SortBool{{}}}}(X:SortBool{{}}, {x_true}))"#),
            "not",
        ),
    ] {
        let error = read(&pattern).expect_err(&pattern);
        // Matched by its debug form, so that the test also builds where the variant is absent.
        assert_eq!(
            format!("{error:?}"),
            format!("RulePattern(TermInPredicatePosition {{ connective: Some({connective:?}) }})"),
            "{pattern}"
        );
        assert!(error.to_string().contains("states no term"), "{error}");
    }
    read(&format!(r#"\not{{SortBool{{}}}}({x_true})"#)).expect("a predicate is read");
}

/// The get-model reader drops the term conjuncts of a conjunction in a positive position (the top
/// `\and`, below `\or` and `\exists`, on the right of `\implies`), where `t ∧ φ` is nonempty only
/// where `φ` is, but no term below `\not`, `\forall`, `\iff` or on the left of `\implies`, where
/// the complement of `t ∧ φ` is not that of `φ`: `\not(X ∧ X = true)` has no predicate part
/// (`not(X = true)` is not what it states), while `X ∧ X = true` has `X = true`.
#[test]
fn the_model_predicate_drops_terms_only_in_positive_positions() {
    let definition = load("").expect("the definition loads");
    let model = |pattern: &str| {
        let pattern =
            k_rust_kore::kore::parser::parse_pattern(pattern).expect("the pattern parses");
        definition
            .admit_unverified(&pattern, &[])
            .internalize_model_predicate()
            .expect("the pattern internalizes")
            .map(|(predicate, _)| predicate)
    };
    let x_true = format!(r#"\equals{{SortBool{{}}, SortBool{{}}}}(X:SortBool{{}}, {TRUE})"#);
    let conjunction = format!(r#"\and{{SortBool{{}}}}(X:SortBool{{}}, {x_true})"#);
    let one = format!(
        r#"\equals{{SortInt{{}}, SortBool{{}}}}(Y:SortInt{{}}, {})"#,
        int(1)
    );
    let positive = [
        conjunction.clone(),
        format!(r#"\or{{SortBool{{}}}}({conjunction}, {x_true})"#),
        format!(
            r#"\exists{{SortBool{{}}}}(Y:SortInt{{}}, \and{{SortBool{{}}}}(X:SortBool{{}}, {one}))"#
        ),
        format!(r#"\implies{{SortBool{{}}}}({x_true}, {conjunction})"#),
    ];
    let strict = [
        format!(r#"\not{{SortBool{{}}}}({conjunction})"#),
        format!(
            r#"\forall{{SortBool{{}}}}(Y:SortInt{{}}, \and{{SortBool{{}}}}(X:SortBool{{}}, {one}))"#
        ),
        format!(r#"\iff{{SortBool{{}}}}({conjunction}, {x_true})"#),
        format!(r#"\implies{{SortBool{{}}}}({conjunction}, {x_true})"#),
    ];
    let mut wrong = Vec::new();
    for pattern in &positive {
        if model(pattern).is_none() {
            wrong.push(format!("{pattern}: no predicate part"));
        }
    }
    for pattern in &strict {
        if let Some(predicate) = model(pattern) {
            wrong.push(format!("{pattern}: {predicate:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
    assert!(
        matches!(model(&conjunction), Some(Predicate::And(conjuncts))
            if matches!(conjuncts.as_ref(), [Predicate::Equals(..)])),
        "{:?}",
        model(&conjunction)
    );
}

/// `SortBool` declared with domain values and no hook `BOOL.Bool`, as a definition compiled
/// without K's prelude declares it.
const UNHOOKED_BOOL: &str = "sort SortBool{} [hasDomainValues{}()]";
/// `SortBool` declared with neither the hook nor domain values.
const VALUELESS_BOOL: &str = "sort SortBool{} []";

/// The term `pattern` is in `definition`.
fn term_of(definition: &BackendDefinition, pattern: &str) -> crate::term::Term {
    let pattern = k_rust_kore::kore::parser::parse_pattern(pattern).expect("the pattern parses");
    definition
        .admit_unverified(&pattern, &[])
        .internalize_term()
        .expect("the term internalizes")
}

/// The predicate `pattern` is when read as written, as a definition's axiom.
fn read_written(
    definition: &BackendDefinition,
    pattern: &str,
) -> Result<Predicate, DefinitionError> {
    let pattern = k_rust_kore::kore::parser::parse_pattern(pattern).expect("the pattern parses");
    crate::rule::internalize_predicate_reading(
        definition,
        &pattern,
        &[],
        crate::definition::UnlicensedInjectionSite::InAxiom,
        crate::rule::PredicateReading::Written,
    )
}

fn decide(definition: &BackendDefinition, predicate: &Predicate) -> Predicate {
    crate::simplify::simplify_predicate_with_solver(
        definition,
        predicate,
        &[],
        crate::simplify::SimplificationOptions::default(),
        &crate::smt::NoSolver,
    )
    .expect("no stop is armed")
    .expect("the simplification succeeds")
}

/// A term read as a predicate states that it is `true`. At a `SortBool` hooked `BOOL.Bool` that
/// is the Boolean, `Predicate::Term`. At a `SortBool` without the hook it is read as written, the
/// equality of the term with the sort's hookless value `true`, and not refused. Only where that
/// sort declares no domain values, so that it has no value `true`, is the term refused, with
/// its own cause; a term of a sort not named `SortBool` is refused as before.
#[test]
fn a_term_read_as_a_predicate_at_an_unhooked_sort_bool_is_its_equality_with_true() {
    let hooked = load("").expect("the definition loads");
    let read = read_written(&hooked, B1).expect("a Boolean term is a predicate");
    assert_eq!(read, Predicate::Term(term_of(&hooked, B1)));

    let unhooked = load_with(UNHOOKED_BOOL, "").expect("the definition loads");
    let read = read_written(&unhooked, B1).expect("an unhooked SortBool term is read as written");
    assert_eq!(
        read,
        Predicate::Equals(term_of(&unhooked, B1), term_of(&unhooked, TRUE))
    );
    // That equality holds by identity where the term is `true` itself.
    let read = read_written(&unhooked, TRUE).expect("true is read as written");
    assert_eq!(decide(&unhooked, &read), Predicate::True);

    let valueless = load_with(VALUELESS_BOOL, "").expect("the definition loads");
    let error = read_written(&valueless, B1).expect_err("SortBool has no value true");
    assert!(
        matches!(
            &error,
            DefinitionError::RulePattern(
                crate::rule::RulePatternError::UnhookedBoolTermWithoutTrue {
                    axiom: None,
                    sentence: None,
                }
            )
        ),
        "{error:?}"
    );
    // The message names the cause: the sort has no domain values, so no `true` to compare with.
    let message = error.to_string();
    assert!(
        message.contains("SortBool{} has no domain values"),
        "{message}"
    );
    assert!(
        message.contains("there is no value true to compare the term with"),
        "{message}"
    );

    // A term of SortInt is no predicate at either declaration of SortBool.
    for definition in [&hooked, &unhooked] {
        let error = read_written(definition, "f{}(X:SortInt{})").expect_err("an Int term");
        assert!(
            matches!(
                &error,
                DefinitionError::RulePattern(
                    crate::rule::RulePatternError::NonBoolTermAsPredicate { .. }
                )
            ),
            "{error:?}"
        );
    }
}

/// The encoding `\equals{SortBool, R}(P, true)` in a condition slot loads at a `SortBool` without
/// the hook too: it is the `\iff` of `P` and `true` read as a predicate, here the equality of
/// the hookless `true` with itself, with each Boolean term of `P` read as its equality with
/// `true`. With the hook the same text reads its terms as `Predicate::Term`. (The Boolean terms
/// are closed, so that the expected predicate does not depend on how the equation renames its
/// variables.)
#[test]
fn the_encoding_at_an_unhooked_sort_bool_loads_as_its_condition_read_as_written() {
    const B1: &str = r#"p1{}(\dv{SortInt{}}("1"))"#;
    const B2: &str = r#"p2{}(\dv{SortInt{}}("2"))"#;
    let source = equation(&format!(
        r#"\equals{{SortBool{{}}, R}}(\or{{SortBool{{}}}}({B1}, {B2}), {TRUE})"#
    ));
    for bool in [HOOKED_BOOL, UNHOOKED_BOOL] {
        let definition = load_with(bool, &source).expect("the encoding loads");
        let truth = term_of(&definition, TRUE);
        let as_written = |pattern: &str| {
            if bool == HOOKED_BOOL {
                Predicate::Term(term_of(&definition, pattern))
            } else {
                Predicate::Equals(term_of(&definition, pattern), truth.clone())
            }
        };
        let requires = equation_of_f(&definition)
            .requires
            .iter()
            .cloned()
            .collect::<Vec<_>>();
        assert_eq!(
            requires,
            [Predicate::Iff(
                std::sync::Arc::new(Predicate::Or(vec![as_written(B1), as_written(B2)].into())),
                std::sync::Arc::new(as_written(TRUE)),
            )],
            "{bool}"
        );
    }
}

/// At a `SortBool` without the hook the encoding's `true = true` holds by identity, so the
/// condition is `P`: `\equals(\top, true)` holds and `\equals(\bottom, true)` does not, as with
/// the hook.
#[test]
fn the_encoding_at_an_unhooked_sort_bool_holds_exactly_where_its_condition_does() {
    for bool in [HOOKED_BOOL, UNHOOKED_BOOL] {
        for (condition, expected) in [("top", Predicate::True), ("bottom", Predicate::False)] {
            let definition = load_with(
                bool,
                &equation(&format!(
                    r#"\equals{{SortBool{{}}, R}}(\{condition}{{SortBool{{}}}}(), {TRUE})"#
                )),
            )
            .expect("the encoding loads");
            let requires = equation_of_f(&definition)
                .requires
                .iter()
                .cloned()
                .collect::<Vec<_>>();
            let decided = requires
                .iter()
                .map(|predicate| decide(&definition, predicate))
                .collect::<Vec<_>>();
            assert_eq!(decided, [expected], "{bool} {condition}: {requires:?}");
        }
    }
}

/// `\equals(P, true)` at a `SortBool` without the hook is an equality of hookless values. Where
/// `P` is the hookless value `false`, the equality fails only if `false` and `true` share no
/// element, sentence (a) of kk:t440-hookless-token-dv, which the written text does not state: a
/// strict scope stops at hookless-token-literal, taking no reading and leaving the equality
/// undecided, and a default scope takes `distinct-elements`, records it, and decides `false`.
/// The contrast is `P = true` itself, an equality that holds by identity in every reading: both
/// modes decide it `true` and record nothing.
#[test]
fn a_failing_equality_with_true_at_an_unhooked_sort_bool_rests_on_hookless_apartness() {
    use crate::open_point::{
        DISTINCT_ELEMENTS, OpenPoint, ParameterReading, ReadingMode, ReadingScope,
    };
    let point = OpenPoint::HOOKLESS_TOKEN_LITERAL;
    let unhooked = load_with(UNHOOKED_BOOL, "").expect("the definition loads");
    let decide_in = |mode: ReadingMode, predicate: &Predicate| {
        let scope = ReadingScope::enter(mode);
        let decided = crate::simplify::simplify_predicate_with_solver(
            &unhooked,
            predicate,
            &[],
            crate::simplify::SimplificationOptions::default(),
            &crate::smt::NoSolver,
        )
        .expect("no stop is armed");
        (decided, scope.opened(), scope.readings())
    };

    let failing = read_written(&unhooked, FALSE).expect("read as written");
    assert_eq!(
        failing,
        Predicate::Equals(term_of(&unhooked, FALSE), term_of(&unhooked, TRUE))
    );
    let (decided, opened, readings) = decide_in(ReadingMode::Strict, &failing);
    assert_ne!(
        decided,
        Ok(Predicate::False),
        "strict: no reading decides it"
    );
    assert_eq!(opened, Some(point.into()), "strict: {decided:?}");
    assert_eq!(readings, []);
    let (decided, opened, readings) = decide_in(ReadingMode::Default, &failing);
    assert_eq!(decided, Ok(Predicate::False));
    assert_eq!(opened, None);
    assert_eq!(readings, [ParameterReading::of(point, DISTINCT_ELEMENTS)]);

    let holding = read_written(&unhooked, TRUE).expect("read as written");
    for mode in [ReadingMode::Strict, ReadingMode::Default] {
        assert_eq!(
            decide_in(mode, &holding),
            (Ok(Predicate::True), None, vec![]),
            "{mode:?}"
        );
    }
}

/// A simplification of a term-level conjunction (`B1 #And B2 => false`) reads the terms of its
/// sides as conjuncts of any sort (`Predicate::Term`). At a `SortBool` hooked `BOOL.Bool` the
/// conjunct `false` is the Boolean `false`, which fails: the conjunct and any conjunction holding
/// it are `\bottom`, in every mode and taking no reading. At a `SortBool` without the hook the
/// same text is a value of a sort with no hook, no Boolean, as a term of `SortInt` would be
/// (whose conjunct is also undecided): nothing decides it, in a strict or a default scope,
/// no reading is taken and no point is opened. Reading the text as the Boolean `false` there
/// would answer which hookless text is the Boolean, silently.
#[test]
fn a_hookless_sort_bool_literal_as_a_conjunct_is_no_boolean() {
    use crate::open_point::{ReadingMode, ReadingScope};
    use crate::rewrite::{Truth, predicate_truth};
    let axiom = format!(
        r#"axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortBool{{}}, R}}(
            \and{{SortBool{{}}}}({B1}, {B2}), \and{{SortBool{{}}}}({FALSE}, \top{{SortBool{{}}}}())))
            [simplification{{}}(""), label{{}}("lem")]"#
    );
    for bool in [HOOKED_BOOL, UNHOOKED_BOOL] {
        let hooked = bool == HOOKED_BOOL;
        let definition = load_with(bool, &axiom).expect("the simplification loads");
        let rules = definition
            .predicate_simplification_theory()
            .values()
            .flatten()
            .collect::<Vec<_>>();
        assert_eq!(rules.len(), 1, "{bool}");
        let conjunct = Predicate::Term(term_of(&definition, FALSE));
        assert!(
            rules[0].rhs.contains(&conjunct),
            "{bool}: {:?}",
            rules[0].rhs
        );
        let conjunction = Predicate::And(
            vec![Predicate::Term(term_of(&definition, B1)), conjunct.clone()].into(),
        );
        let expected = if hooked { Truth::False } else { Truth::Unknown };
        assert_eq!(predicate_truth(&conjunct), expected, "{bool}");
        assert_eq!(predicate_truth(&conjunction), expected, "{bool}");
        // The contrast at another sort: a term of SortInt as a conjunct is undecided too.
        let integer = Predicate::Term(term_of(&definition, &int(0)));
        assert_eq!(predicate_truth(&integer), Truth::Unknown, "{bool}");
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            let scope = ReadingScope::enter(mode);
            let decided = crate::simplify::simplify_predicate_with_solver(
                &definition,
                &conjunct,
                &[],
                crate::simplify::SimplificationOptions::default(),
                &crate::smt::NoSolver,
            )
            .expect("no stop is armed");
            let (opened, readings) = (scope.opened(), scope.readings());
            drop(scope);
            if hooked {
                assert_eq!(decided, Ok(Predicate::False), "{mode:?}");
            } else {
                assert_eq!(decided, Ok(conjunct.clone()), "{mode:?}");
            }
            assert_eq!((opened, readings), (None, vec![]), "{bool} {mode:?}");
        }
    }
}

/// The truth of a `SortBool` term as a predicate reads the sort's name, with the mark of a sort
/// with no hook as the only sign that a value is no Boolean. At a `SortBool` hooked `BOOL.Bool`,
/// `false` as a predicate is `False` and `true` is `True`; at one with no hook both are
/// undecided (texts of a sort with no hook). A `SortBool` hooked otherwise (`STRING.String`, or
/// a hook the backend does not know) would give unmarked values read as the Booleans: the load
/// refuses it, naming the sort and the hook, rather than answer about strings as Booleans.
#[test]
fn a_builtin_named_sort_bool_is_a_boolean_by_its_hook_or_refused() {
    use crate::rewrite::{Truth, predicate_truth};
    for (bool, truths) in [
        (HOOKED_BOOL, Some((Truth::False, Truth::True))),
        (UNHOOKED_BOOL, Some((Truth::Unknown, Truth::Unknown))),
        (
            r#"hooked-sort SortBool{} [hook{}("STRING.String"), hasDomainValues{}()]"#,
            None,
        ),
        (
            r#"hooked-sort SortBool{} [hook{}("UNKNOWN.Bool"), hasDomainValues{}()]"#,
            None,
        ),
    ] {
        let loaded = load_with(bool, "");
        let Some((false_truth, true_truth)) = truths else {
            let refusal = loaded.as_ref().err();
            let Some(DefinitionError::BuiltinNameWithOtherHook { sort, hook }) = refusal else {
                panic!("{bool}: {refusal:?}");
            };
            assert_eq!(sort, "SortBool", "{bool}");
            assert!(bool.contains(&format!(r#"("{hook}")"#)), "{bool}: {hook}");
            assert_ne!(hook, "BOOL.Bool");
            continue;
        };
        let definition = loaded.expect("the definition loads");
        assert_eq!(
            predicate_truth(&Predicate::Term(term_of(&definition, FALSE))),
            false_truth,
            "{bool}"
        );
        assert_eq!(
            predicate_truth(&Predicate::Term(term_of(&definition, TRUE))),
            true_truth,
            "{bool}"
        );
    }
}
