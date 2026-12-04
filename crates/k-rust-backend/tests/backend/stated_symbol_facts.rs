//! The facts a text's written sentences state of its symbols, read by their form at load
//! (`k_rust_kore::kore::stated_facts`): every symbol holds its own, and a sentence read as a
//! fact is classified as nothing else.

use k_rust_backend::{
    definition::{BackendDefinition, DefinitionError},
    fresh::FreshCounter,
    matching::MissingFact,
    rewrite::{IndeterminateReason, Pattern, RewriteResult, rewrite_step},
    rule::{AxiomError, Predicate},
    simplify::SimplificationOptions,
    smt::NoSolver,
    term::{HeadRole, Sort},
};
use k_rust_kore::kore::{parser::parse_definition, silence::Silence};

use std::sync::Arc;

use crate::support::{internal_term, unstopped::simplify_predicate_with_solver};

/// Two constructors of one argument, `c` and `d`, and a constant `a`, with `axioms` written
/// after them, every axiom carrying no attribute.
fn text(axioms: &str) -> String {
    format!(
        r#"[]
    module MAIN
        sort SortS{{}} []
        symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol c{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol d{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        {axioms}
    endmodule []"#
    )
}

fn internalize(source: &str) -> Result<BackendDefinition, DefinitionError> {
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
}

/// A kompiled text writes the one-value sentence (form F1) of every symbol it declares
/// `constructor{}()` but the prelude's `kseq` and `dotk`. The written sentence exempts no
/// constructor kk:t400-ctor-functional's reader's test selects from that row's `one-value`
/// (ruling a8 (ii): under `at-least-one` it states its at-least part alone), so a step that
/// uses a constructor's at most one value asks the reading at every selected constructor and
/// at those two, which no sentence states it of
/// (`SymbolAttributes::one_value_rests_on_constructor_reading`). Checked on a committed
/// kompiled text, every declaration read from its syntax.
#[test]
fn a_kompiled_text_states_the_one_value_of_every_constructor_but_kseq_and_dotk() {
    let text = include_str!(
        "../../../../krs/semantics/kore/cases/c03-nondet/definition.kompile-7.1.337-haskell.kore"
    );
    let syntax = parse_definition(text).expect("the kompiled text parses");
    let main = syntax.modules.last().expect("a module").name.clone();
    let definition = BackendDefinition::internalize(&syntax, &main).expect("it internalizes");
    let mut unstated = Vec::new();
    let mut constructors = 0;
    for module in &syntax.modules {
        for sentence in &module.sentences {
            let k_rust_kore::kore::ast::Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } = sentence
            else {
                continue;
            };
            if !attributes.has(k_rust_kore::names::KoreAttribute::Constructor) {
                continue;
            }
            let Some(loaded) = definition.symbols().get(symbol.name.as_str()) else {
                continue;
            };
            constructors += 1;
            if !loaded.attributes.stated_facts().one_value() {
                unstated.push(symbol.name.clone());
            }
        }
    }
    unstated.sort();
    assert!(constructors > 2, "{constructors}");
    assert_eq!(unstated, ["dotk", "kseq"]);
}

const APART: &str = r"axiom{} \not{SortS{}}(\and{SortS{}}(c{}(X:SortS{}), d{}(Y:SortS{}))) []";
const ONE_VALUE: &str =
    r"axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(c{}(X:SortS{}), V:SortS{})) []";
const ONE_WAY: &str = r"axiom{} \implies{SortS{}}(
            \and{SortS{}}(d{}(X:SortS{}), d{}(Y:SortS{})),
            d{}(\and{SortS{}}(Y:SortS{}, X:SortS{}))) []";

/// Each form, written with no sentence attribute, is read as its fact of the symbols it names,
/// and the text loads: the sentences are laws, no rule. A symbol of no argument is one way with
/// no sentence; a symbol of one argument is one way only by a sentence.
#[test]
fn each_written_fact_form_is_read_into_its_symbols() {
    let definition = internalize(&text(&[APART, ONE_VALUE, ONE_WAY].join("\n        ")))
        .expect("a text whose axioms are fact sentences should load");
    let facts = |name: &str| definition.symbols()[name].attributes.stated_facts().clone();
    assert!(facts("c").apart_from("d") && facts("d").apart_from("c"));
    assert!(!facts("c").apart_from("a"));
    assert!(facts("c").one_value() && !facts("d").one_value());
    assert!(facts("d").one_way() && !facts("c").one_way());
    assert!(facts("a").one_way());
}

/// A sentence of no form is classified as before: `\not(\and(c(X), d(X)))` separates the two
/// images only at equal arguments, a weaker sentence than apartness, so it is no fact and stays
/// an axiom the backend does not read. The contrast differs only in the shared variable: with
/// two variables it is the apart form, read, and the text loads.
#[test]
fn a_sentence_outside_the_forms_is_not_read_as_a_fact() {
    let shared = r"axiom{} \not{SortS{}}(\and{SortS{}}(c{}(X:SortS{}), d{}(X:SortS{}))) []";
    assert!(matches!(
        internalize(&text(shared)),
        Err(DefinitionError::Axiom(AxiomError::TheorySentence(_)))
    ));
    let loaded = internalize(&text(APART)).expect("the apart form is read");
    assert!(
        loaded.symbols()["c"]
            .attributes
            .stated_facts()
            .apart_from("d")
    );
}

/// An `anywhere{}()` head with no `function{}()` keeps the equation-head role, and it has
/// exactly one value at every argument exactly when a sentence states it: the one-value form at
/// the head's sorts is read into it, and its applications owe no definedness. The contrast
/// differs only in that sentence: the head is the same equation head, and owes definedness.
///
/// Neither head has rigid normal forms. The role is operational (the head's equations fire);
/// rigidity is the claim that two normal forms are different values, which `anywhere{}()` does
/// not state (`kk:t490`: it adds no sentence), and the one-value sentence states that an
/// application has one value, not that it differs from another's: a plain `anywhere` head is
/// never rigid, with or without the sentence.
#[test]
fn an_anywhere_head_has_one_value_exactly_when_a_sentence_states_it() {
    let head = |sentence: &str| {
        let definition = internalize(&text(&format!(
            "symbol h{{}}(SortS{{}}) : SortS{{}} [anywhere{{}}(), injective{{}}()]\n        {sentence}"
        )))
        .expect("an anywhere head loads");
        definition.symbols()["h"].attributes.clone()
    };
    let stated = head(
        r"axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(h{}(X0:SortS{}), Val:SortS{})) []",
    );
    assert_eq!(stated.head_role(), HeadRole::EquationHead);
    assert!(stated.is_plain() && stated.stated_facts().one_value());
    assert!(stated.exactly_one_value() && stated.is_total_function());
    assert!(!stated.has_rigid_normal_forms());
    let unstated = head("");
    assert_eq!(unstated.head_role(), HeadRole::EquationHead);
    assert!(unstated.is_plain() && !unstated.stated_facts().one_value());
    assert!(!unstated.exactly_one_value() && unstated.owes_definedness());
    assert!(!unstated.has_rigid_normal_forms());
}

/// A function declared `function{}()` alone, with no `total{}()` and no `functional{}()`, has
/// exactly one value at every argument where a written sentence of form F1 states it: the
/// sentence is in the theory whatever the attributes (introduction-to-matching-logic.tex:960-964;
/// kk:t397 reason (2)), so its applications owe no definedness. A sort-parametric function's F1
/// written at the axiom's own sort variable holds at every instance of it, so the instance
/// `g{SortS{}}` has one value too. The contrasts differ only in the sentence: without it the
/// function owes definedness, and an F1 written at one instance (`SortS{}`) states one value at
/// that instance only (the a8 ruling of 2026-12-01, kk:t454 (3)).
#[test]
fn a_written_one_value_sentence_makes_a_partial_function_total_at_every_instance() {
    let load = |sentence: &str| {
        internalize(&text(&format!(
            "symbol f{{}}(SortS{{}}) : SortS{{}} [function{{}}()]\n        \
             symbol g{{T}}(T) : T [function{{}}()]\n        {sentence}"
        )))
        .expect("the functions load")
    };
    let f_stated =
        r"axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, f{}(X0:SortS{}))) []";
    let g_stated = r"axiom{R, T} \exists{R}(Val:T, \equals{T, R}(g{T}(X0:T), Val:T)) []";
    let stated = load(&[f_stated, g_stated].join("\n        "));
    for name in ["f", "g"] {
        let attributes = &stated.symbols()[name].attributes;
        assert!(attributes.stated_facts().one_value(), "{name}");
        assert!(
            attributes.exactly_one_value()
                && attributes.is_total_function()
                && !attributes.owes_definedness(),
            "{name}"
        );
    }
    for source in ["f{}(c{}(a{}()))", "g{SortS{}}(c{}(a{}()))"] {
        assert!(
            internal_term(&stated, source).attributes().ceil_free(),
            "{source}"
        );
    }
    let at_one_instance = r"axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(g{SortS{}}(X0:SortS{}), Val:SortS{})) []";
    let unstated = load("");
    for name in ["f", "g"] {
        let attributes = &unstated.symbols()[name].attributes;
        assert!(!attributes.stated_facts().one_value(), "{name}");
        assert!(
            !attributes.exactly_one_value() && attributes.owes_definedness(),
            "{name}"
        );
    }
    // Written at the one instance `SortS{}`, the sentence states one value there and nowhere
    // else (kk:t454 (3)): `g{SortS{}}(..)` owes no definedness, while `g{SortT{}}(..)`, which
    // differs only in the instance, owes it, and so does every instance at once.
    let one_instance = load(&format!(
        "sort SortT{{}} []\n        \
         symbol b{{}}() : SortT{{}} [constructor{{}}(), functional{{}}()]\n        \
         {at_one_instance}"
    ));
    let g = &one_instance.symbols()["g"].attributes;
    assert!(!g.stated_facts().one_value() && !g.exactly_one_value());
    assert!(g.exactly_one_value_at(&[Sort::simple("SortS")]));
    assert!(!g.exactly_one_value_at(&[Sort::simple("SortT")]));
    assert!(!g.exactly_one_value_at(&[Sort::variable("Q")]));
    assert!(
        internal_term(&one_instance, "g{SortS{}}(c{}(a{}()))")
            .attributes()
            .ceil_free()
    );
    assert!(
        !internal_term(&one_instance, "g{SortT{}}(b{}())")
            .attributes()
            .ceil_free()
    );
}

/// The fixtures whose anywhere heads mean one value at every argument state it by the written
/// sentence, not by an attribute: each such head is a plain equation head with exactly one value.
#[test]
fn the_fixtures_anywhere_heads_have_their_one_value_from_a_sentence() {
    let cases = [
        (
            include_str!("../fixtures/cell-map-coverage.kore"),
            "CELL-MAP-COVERAGE",
            &["heat"][..],
        ),
        (
            include_str!("../fixtures/cell-set-coverage.kore"),
            "CELL-SET-COVERAGE",
            &["heat"][..],
        ),
        (
            include_str!("../fixtures/rewrite-coverage.kore"),
            "REWRITE-COVERAGE",
            &["box", "overloadedList"][..],
        ),
        (
            include_str!("../fixtures/simplifier-growth.kore"),
            "MAIN",
            &["stuck"][..],
        ),
    ];
    for (source, module, heads) in cases {
        let syntax = parse_definition(source).expect("fixture should parse");
        let definition = BackendDefinition::internalize(&syntax, module)
            .unwrap_or_else(|error| panic!("{module} should load: {error}"));
        for head in heads {
            let attributes = &definition.symbols()[*head].attributes;
            assert_eq!(
                attributes.head_role(),
                HeadRole::EquationHead,
                "{module} {head}"
            );
            assert!(
                attributes.is_plain()
                    && attributes.stated_facts().one_value()
                    && attributes.exactly_one_value(),
                "{module} {head}"
            );
        }
    }
}

/// A text whose binary `plus` carries `unit{}(e())` when `unit` holds, with `axiom`
/// written after the declarations as the module's fifth sentence (index 4).
fn unit_text(unit: bool, axiom: &str) -> String {
    let plus_attributes = if unit { "unit{}(e{}())" } else { "" };
    format!(
        r#"[]
    module MAIN
        sort SortS{{}} []
        symbol plus{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [{plus_attributes}]
        symbol e{{}}() : SortS{{}} []
        symbol x{{}}() : SortS{{}} []
        {axiom}
    endmodule []"#
    )
}

/// kk:t100-ctor-unit's erratum form at a unit symbol, written as an axiom with a sort
/// parameter, is outside the erratum's exact form: the load passes it at the named silence. The
/// text loads (the sentence is no rule and no refusal), the sentence is not read as the
/// apartness of `plus` and `x`, and the definition keeps its position with the silence. The
/// cause is the unit symbol: with `unit{}()` taken off `plus` the same sentence is read as the
/// apartness and passes no silence.
#[test]
fn a_unit_symbols_apartness_under_a_sort_parameter_loads_as_a_named_silence() {
    let variant = r"axiom{R} \not{SortS{}}(\and{SortS{}}(plus{}(X:SortS{}, Y:SortS{}), x{}())) []";
    let definition = internalize(&unit_text(true, variant))
        .expect("a sentence at a named silence is no refusal");
    assert!(
        !definition.symbols()["plus"]
            .attributes
            .stated_facts()
            .apart_from("x")
    );
    assert_eq!(
        definition.passed_silences(),
        [(
            ("MAIN".into(), 4),
            Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS
        )]
    );

    let without_unit = internalize(&unit_text(false, variant))
        .expect("the apart form at a symbol without a unit is read");
    assert!(
        without_unit.symbols()["plus"]
            .attributes
            .stated_facts()
            .apart_from("x")
    );
    assert!(without_unit.passed_silences().is_empty());
}

/// One rule `pair(X, X) => done` at a constructor `pair`, and a plain constant `g` (no
/// attribute), with `axioms` written after them.
fn non_linear_text(axioms: &str) -> String {
    format!(
        r#"[]
    module MAIN
        sort SortS{{}} []
        symbol pair{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol done{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol g{{}}() : SortS{{}} []
        axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(\top{{SortS{{}}}}(), pair{{}}(X:SortS{{}}, X:SortS{{}})), \and{{SortS{{}}}}(\top{{SortS{{}}}}(), done{{}}())) []
        {axioms}
    endmodule []"#
    )
}

/// The step from `pair(g, g)` at [`non_linear_text`] with `axioms`.
fn non_linear_step(axioms: &str) -> (BackendDefinition, RewriteResult) {
    let definition = internalize(&non_linear_text(axioms)).expect("the text loads");
    let subject = Pattern {
        term: internal_term(&definition, "pair{}(g{}(), g{}())"),
        constraints: Vec::new(),
    };
    let step = rewrite_step(&definition, &subject, &mut FreshCounter::default())
        .expect("the step is not stopped");
    (definition, step)
}

/// A variable written twice binds one element, so `pair(X, X)` matches `pair(g, g)` only where
/// `g` denotes at most one element. No sentence states that of the plain constant `g`, so the
/// step meets the named silence `unstated-symbol-fact`: the rule's attempt is unsupported, the
/// step gives no successors, and the leaf's description names the silence. The contrast differs
/// only in the one-value sentence of `g`: the rule applies, and the step reaches `done`.
#[test]
fn a_plain_application_bound_twice_needs_its_stated_one_value() {
    let (_, step) = non_linear_step("");
    let RewriteResult::Indeterminate { reason, .. } = &step else {
        panic!("a non-linear binding of g without its one value is unsupported: {step:#?}");
    };
    let IndeterminateReason::UnstatedFact { fact, .. } = reason else {
        panic!("the attempt names the missing fact: {reason:#?}");
    };
    assert_eq!(fact, &MissingFact::OneValue("g".into()));
    assert_eq!(fact.silence(), Silence::UNSTATED_SYMBOL_FACT);
    let detail = reason.at(&Sort::simple("SortS")).to_string();
    assert!(
        detail.contains("unstated-symbol-fact")
            && detail.contains("kk:t423-unstated-fact-conditional-end"),
        "{detail}"
    );

    let (definition, step) = non_linear_step(
        r"axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(g{}(), V:SortS{})) []",
    );
    let done = internal_term(&definition, "done{}()");
    let reached = match &step {
        RewriteResult::Finished(applied) => vec![applied.pattern.term.clone()],
        RewriteResult::Branch { branches, .. } => branches
            .iter()
            .map(|branch| branch.pattern.term.clone())
            .collect(),
        other => panic!("with g's one value stated the rule applies: {other:#?}"),
    };
    assert_eq!(reached, [done]);
}

/// Three plain constants `a`, `b` and `c` (no attribute), with `axioms` written after them.
fn constants_text(axioms: &[&str]) -> String {
    format!(
        r#"[]
    module MAIN
        sort SortS{{}} []
        symbol a{{}}() : SortS{{}} []
        symbol b{{}}() : SortS{{}} []
        symbol c{{}}() : SortS{{}} []
        {}
    endmodule []"#,
        axioms.join("\n        ")
    )
}

/// The one-value sentence (form F1) of the constant `name`.
fn one_value(name: &str) -> String {
    format!(
        r"axiom{{R}} \exists{{R}}(V:SortS{{}}, \equals{{SortS{{}}, R}}(V:SortS{{}}, {name}{{}}())) []"
    )
}

/// The sentence stating the constants `left` and `right` apart (form F2).
fn apart(left: &str, right: &str) -> String {
    format!(r"axiom{{}} \not{{SortS{{}}}}(\and{{SortS{{}}}}({left}{{}}(), {right}{{}}())) []")
}

/// `\equals(left(), right())` and its negation, each simplified at `definition`, and whether the
/// two constants are read as distinct values (`Term::structurally_distinct_after_normalization`,
/// what a predicate's truth reads).
fn equality_of(
    definition: &BackendDefinition,
    left: &str,
    right: &str,
) -> (Predicate, Predicate, bool) {
    equality_of_patterns(
        definition,
        &format!("{left}{{}}()"),
        &format!("{right}{{}}()"),
    )
}

/// [`equality_of`] for two patterns written in KORE.
fn equality_of_patterns(
    definition: &BackendDefinition,
    left: &str,
    right: &str,
) -> (Predicate, Predicate, bool) {
    let left = internal_term(definition, left);
    let right = internal_term(definition, right);
    let equals = Predicate::Equals(left.clone(), right.clone());
    let simplify = |predicate: &Predicate| {
        simplify_predicate_with_solver(
            definition,
            predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the predicate simplifies")
    };
    (
        simplify(&equals),
        simplify(&Predicate::Not(Arc::new(equals.clone()))),
        left.structurally_distinct_after_normalization(&right),
    )
}

/// A sentence states `a` and `b` apart and each has one value: no element is both, and each is
/// one element, so `\equals(a, b)` is false and its negation true, and the two are distinct
/// values. The contrast differs only in the apart sentence: with none, the text has models
/// where `a` and `b` are one element and models where they are two, so the equation stays as
/// written and the two are not read as distinct. The pair the sentence does not name, `a` and
/// `c`, stays undecided beside it.
#[test]
fn an_equation_of_two_constants_stated_apart_is_refuted() {
    let values = [one_value("a"), one_value("b"), one_value("c")];
    let stated: Vec<String> = values.iter().cloned().chain([apart("a", "b")]).collect();
    let definition = internalize(&constants_text(
        &stated.iter().map(String::as_str).collect::<Vec<_>>(),
    ))
    .expect("the text loads");
    assert_eq!(
        equality_of(&definition, "a", "b"),
        (Predicate::False, Predicate::True, true)
    );
    assert_eq!(
        equality_of(&definition, "b", "a"),
        (Predicate::False, Predicate::True, true)
    );
    let (equation, _, distinct) = equality_of(&definition, "a", "c");
    assert!(
        matches!(equation, Predicate::Equals(..)) && !distinct,
        "{equation:?}"
    );

    let unstated = internalize(&constants_text(
        &values.iter().map(String::as_str).collect::<Vec<_>>(),
    ))
    .expect("the text loads");
    let (equation, negation, distinct) = equality_of(&unstated, "a", "b");
    assert!(matches!(equation, Predicate::Equals(..)), "{equation:?}");
    assert!(matches!(negation, Predicate::Not(_)), "{negation:?}");
    assert!(!distinct);
}

/// Apart with no one value stated: the images share no element, but each may be empty, and two
/// empty sides are `\equals`. So `\equals(a, b)` is not false; it is not decided either, and the
/// two are not read as distinct values.
#[test]
fn constants_stated_apart_without_a_value_are_no_distinct_values() {
    let apart = apart("a", "b");
    let definition = internalize(&constants_text(&[&apart])).expect("the text loads");
    let (equation, negation, distinct) = equality_of(&definition, "a", "b");
    assert!(matches!(equation, Predicate::Equals(..)), "{equation:?}");
    assert!(matches!(negation, Predicate::Not(_)), "{negation:?}");
    assert!(!distinct);
}

/// kk:t423-unstated-fact-conditional-end's sentences: each constant has one value, and its
/// line 12 states that no element is both an `a` and a `c`, form F2 with no argument. The load
/// reads it as that one fact, so `a = c` is refuted and `a = b`, of which no sentence speaks,
/// stays an equation.
#[test]
fn the_t423_disjointness_of_a_and_c_refutes_their_equation_only() {
    let sentences = [
        one_value("a"),
        one_value("b"),
        one_value("c"),
        apart("a", "c"),
    ];
    let definition = internalize(&constants_text(
        &sentences.iter().map(String::as_str).collect::<Vec<_>>(),
    ))
    .expect("the text loads");
    let facts = |name: &str| definition.symbols()[name].attributes.stated_facts().clone();
    assert!(facts("a").apart_from("c") && facts("c").apart_from("a"));
    assert!(!facts("a").apart_from("b") && !facts("b").apart_from("c"));
    assert_eq!(
        equality_of(&definition, "a", "c"),
        (Predicate::False, Predicate::True, true)
    );
    let (equation, _, distinct) = equality_of(&definition, "a", "b");
    assert!(
        matches!(equation, Predicate::Equals(..)) && !distinct,
        "{equation:?}"
    );
}

/// Plain constants `a`, `b` and `g` (no attribute), each with one value and `a` and `b` stated
/// apart, except `g`'s value where `g_has_a_value` is false; a constructor constant `k`, two
/// constructors `c` and `d` of one argument and a constructor `pair` of two.
fn enclosing_text(g_has_a_value: bool) -> String {
    let mut sentences = vec![one_value("a"), one_value("b"), apart("a", "b")];
    if g_has_a_value {
        sentences.push(one_value("g"));
    }
    format!(
        r#"[]
    module MAIN
        sort SortS{{}} []
        symbol a{{}}() : SortS{{}} []
        symbol b{{}}() : SortS{{}} []
        symbol g{{}}() : SortS{{}} []
        symbol k{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol c{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol d{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol pair{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        {}
    endmodule []"#,
        sentences.join("\n        ")
    )
}

/// Application is pointwise: where `g` denotes no element, `c(g)` and `d(g)` denote none, and
/// so do `pair(a, g)` and `pair(b, g)`. Each pair is apart (distinct constructors; `a` and `b`
/// stated apart), and two apart sides are `\equals` exactly where both are empty, so with `g`'s
/// value unstated neither equation is false, nor read as two distinct values. The contrasts
/// differ only in `g`'s one value, which makes every side defined and both equations false; and
/// in one side, `d(k)`, defined by construction whatever `g` is, which refutes `c(g) = d(k)`.
#[test]
fn an_apart_pair_with_a_possibly_undefined_argument_is_no_refutation() {
    let undefined = internalize(&enclosing_text(false)).expect("the text loads");
    assert!(
        !internal_term(&undefined, "c{}(g{}())")
            .attributes()
            .constructor_like
    );
    // The simplifier reads the equation as both sides empty, which is `g` having no value.
    let g_defined = Predicate::Ceil(internal_term(&undefined, "g{}()"));
    for (left, right) in [
        ("c{}(g{}())", "d{}(g{}())"),
        ("pair{}(a{}(), g{}())", "pair{}(b{}(), g{}())"),
    ] {
        assert_eq!(
            equality_of_patterns(&undefined, left, right),
            (
                Predicate::Not(Arc::new(g_defined.clone())),
                g_defined.clone(),
                false
            ),
            "{left} = {right}"
        );
    }
    assert_eq!(
        equality_of_patterns(&undefined, "c{}(g{}())", "d{}(k{}())"),
        (Predicate::False, Predicate::True, true)
    );

    let defined = internalize(&enclosing_text(true)).expect("the text loads");
    for (left, right) in [
        ("c{}(g{}())", "d{}(g{}())"),
        ("pair{}(a{}(), g{}())", "pair{}(b{}(), g{}())"),
    ] {
        assert_eq!(
            equality_of_patterns(&defined, left, right),
            (Predicate::False, Predicate::True, true),
            "{left} = {right}"
        );
    }
}

/// Plain constants `a` and `b` and a plain `c` of one argument (no attribute), each with one
/// value and `a` and `b` stated apart, and `c` stated one way (form F3) where `one_way` holds.
fn one_way_text(one_way: bool) -> String {
    let mut sentences = vec![
        one_value("a"),
        one_value("b"),
        r"axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, c{}(X0:SortS{}))) []"
            .to_owned(),
        apart("a", "b"),
    ];
    if one_way {
        sentences.push(
            r"axiom{} \implies{SortS{}}(\and{SortS{}}(c{}(X0:SortS{}), c{}(Y0:SortS{})), c{}(\and{SortS{}}(X0:SortS{}, Y0:SortS{}))) []"
                .to_owned(),
        );
    }
    format!(
        r#"[]
    module MAIN
        sort SortS{{}} []
        symbol a{{}}() : SortS{{}} []
        symbol b{{}}() : SortS{{}} []
        symbol c{{}}(SortS{{}}) : SortS{{}} []
        {}
    endmodule []"#,
        sentences.join("\n        ")
    )
}

/// `c` applied `depth` times to `leaf`.
fn nested_c(depth: usize, leaf: &str) -> String {
    (0..depth).fold(format!("{leaf}{{}}()"), |inner, _| {
        format!("c{{}}({inner})")
    })
}

/// A written one-way sentence (F3) of `c` states that `c(x)` and `c(y)` meet only in `c` of
/// the meet of `x` and `y`, and an application at an empty argument is empty, so `c(a)` and
/// `c(b)` share no element where `a` and `b` share none, which a sentence states. Each has one
/// value, so `\equals(c(a), c(b))` is false and the two are distinct values, at any depth of
/// `c`, below the recursion's levels and past them on the work list. The contrast differs only
/// in the one-way sentence: a symbol with no attribute may map two elements to one, so the
/// equation stays as written.
#[test]
fn applications_of_a_symbol_stated_one_way_are_apart_at_apart_arguments() {
    let stated = internalize(&one_way_text(true)).expect("the text loads");
    assert!(stated.symbols()["c"].attributes.stated_facts().one_way());
    for depth in [1, 12] {
        let (left, right) = (nested_c(depth, "a"), nested_c(depth, "b"));
        assert_eq!(
            equality_of_patterns(&stated, &left, &right),
            (Predicate::False, Predicate::True, true),
            "depth {depth}"
        );
    }
    let unstated = internalize(&one_way_text(false)).expect("the text loads");
    let (equation, _, distinct) = equality_of_patterns(&unstated, "c{}(a{}())", "c{}(b{}())");
    assert!(
        matches!(equation, Predicate::Equals(..)) && !distinct,
        "{equation:?}"
    );
}

/// The written subsort sentence of `Sort{sub} < Sort{sup}`.
fn subsort_sentence(sub: &str, sup: &str) -> String {
    format!(
        r"axiom{{R}} \exists{{R}}(Val:Sort{sup}{{}}, \equals{{Sort{sup}{{}}, R}}(Val:Sort{sup}{{}}, inj{{Sort{sub}{{}}, Sort{sup}{{}}}}(From:Sort{sub}{{}}))) [subsort{{Sort{sub}{{}}, Sort{sup}{{}}}}()]"
    )
}

/// Sorts `U`, `S`, `T` and `K`, the injection, a plain constant `a` of `U` with one value (form
/// F1), the subsort sentences `subsorts`, then `sentences`.
fn injection_text(subsorts: &[(&str, &str)], sentences: &[&str]) -> String {
    let mut written = vec![
        r"axiom{R} \exists{R}(V:SortU{}, \equals{SortU{}, R}(V:SortU{}, a{}())) []".to_owned(),
    ];
    written.extend(subsorts.iter().map(|(sub, sup)| subsort_sentence(sub, sup)));
    written.extend(sentences.iter().map(|sentence| (*sentence).to_owned()));
    format!(
        r#"[]
    module MAIN
        sort SortU{{}} []
        sort SortS{{}} []
        sort SortT{{}} []
        sort SortK{{}} []
        symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
        symbol a{{}}() : SortU{{}} []
        {}
    endmodule []"#,
        written.join("\n        ")
    )
}

/// The simple sorts named `names`.
fn sorts(names: &[&str]) -> Vec<Sort> {
    names.iter().map(|name| Sort::simple(*name)).collect()
}

/// The source sorts at which kk:t401-inj-ctor-distinct's convention holds of `name`, in order.
fn injection_sources(definition: &BackendDefinition, name: &str) -> Vec<Sort> {
    definition.symbols()[name]
        .attributes
        .injection_sources_apart()
        .iter()
        .cloned()
        .collect()
}

/// kk:t401-inj-ctor-distinct's convention ([ruling] (1), settled; [ruling.kore] (6)): a symbol
/// the scope test of its [ruling.kore] (4) selects, here a plain constant `c` of `T` with no
/// attribute and one value, is apart from every injection into `T` from a sort strictly below
/// it in the closure of the written subsort axioms, `U < S < T` giving `U` and `S` though only
/// `U < S` and `S < T` are written. `inj{U, T}(a)` has one value, so `\equals(c, inj{U, T}(a))`
/// is false and the two are distinct values, and so at `inj{S, T}(inj{U, S}(a))`. The contrast
/// is a text without the subsort sentence of `S < T`: no pair has `T` above it, so nothing is
/// added and the equation of `c` and `inj{U, S}(a)`'s image stays undecided where it is well
/// sorted (here at `S`, with `c` of `S`).
#[test]
fn a_symbol_in_the_convention_scope_is_apart_from_an_injection_into_its_sort() {
    let one_value = r"axiom{R} \exists{R}(V:SortT{}, \equals{SortT{}, R}(V:SortT{}, c{}())) []";
    let definition = internalize(&injection_text(
        &[("U", "S"), ("S", "T")],
        &[r"symbol c{}() : SortT{} []", one_value],
    ))
    .expect("the text loads");
    assert_eq!(
        injection_sources(&definition, "c"),
        sorts(&["SortS", "SortU"])
    );
    for injection in [
        r"inj{SortU{}, SortT{}}(a{}())",
        r"inj{SortS{}, SortT{}}(inj{SortU{}, SortS{}}(a{}()))",
    ] {
        assert_eq!(
            equality_of_patterns(&definition, "c{}()", injection),
            (Predicate::False, Predicate::True, true),
            "{injection}"
        );
        assert_eq!(
            equality_of_patterns(&definition, injection, "c{}()"),
            (Predicate::False, Predicate::True, true),
            "{injection}, reversed"
        );
    }

    let one_value_s = r"axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, c{}())) []";
    let unrelated = internalize(&injection_text(
        &[("U", "T")],
        &[r"symbol c{}() : SortS{} []", one_value_s],
    ))
    .expect("the text loads");
    assert!(injection_sources(&unrelated, "c").is_empty());
}

/// The scope test reads the written text's keys: a symbol carrying any of `function`,
/// `sortInjection`, `anywhere`, `macro`, `macro-rec`, `alias`, `alias-rec`, `idem` or `unit`,
/// declared by a hooked-symbol sentence, or named by a `symbol-overload{}()` attribute, is left
/// out, and so is one whose sort is not strictly above the source (`S` and `T` each below the
/// other) or is `SortK`. The contrast in every text is a sibling `g` with no attribute, in scope
/// at `U < T`; `assoc` and `comm` are no exclusion.
#[test]
fn the_convention_scope_leaves_out_each_excluded_key_and_every_non_strict_pair() {
    let binary = |attributes: &str| {
        injection_text(
            &[("U", "T")],
            &[
                r"symbol g{}(SortT{}, SortT{}) : SortT{} []",
                &format!(r"symbol h{{}}(SortT{{}}, SortT{{}}) : SortT{{}} [{attributes}]"),
                r"symbol e{}() : SortT{} []",
            ],
        )
    };
    for attributes in [
        "function{}()",
        "sortInjection{}()",
        "anywhere{}()",
        "macro{}()",
        "macro-rec{}()",
        "alias'Kywd'{}()",
        "alias-rec{}()",
        "idem{}()",
        "unit{}(e{}())",
    ] {
        let definition = internalize(&binary(attributes)).expect(attributes);
        assert!(
            injection_sources(&definition, "h").is_empty(),
            "{attributes}"
        );
        // `h` written `sortInjection{}()` is a second such symbol beside `inj`: which of them
        // the convention is about is unstated (kk:t841-several-sort-injections [ruling] (4)),
        // so it adds no sentence and `g` is out of its scope too (PROBEC-2).
        let g_sources = if attributes == "sortInjection{}()" {
            sorts(&[])
        } else {
            sorts(&["SortU"])
        };
        assert_eq!(
            injection_sources(&definition, "g"),
            g_sources,
            "{attributes}"
        );
    }
    for attributes in ["assoc{}()", "comm{}()", "constructor{}()"] {
        let definition = internalize(&binary(attributes)).expect(attributes);
        assert_eq!(
            injection_sources(&definition, "h"),
            sorts(&["SortU"]),
            "{attributes}"
        );
    }

    let hooked = internalize(&injection_text(
        &[("U", "T")],
        &[
            r"symbol g{}() : SortT{} []",
            r#"hooked-symbol h{}() : SortT{} [constructor{}(), hook{}("T401.none")]"#,
        ],
    ))
    .expect("the hooked text loads");
    assert!(injection_sources(&hooked, "h").is_empty());
    assert_eq!(injection_sources(&hooked, "g"), sorts(&["SortU"]));

    // `o = inj{U, T}(p)` is the overload's sentence; it would contradict the convention at `o`,
    // which the attribute's argument leaves out.
    let overload = internalize(&injection_text(
        &[("U", "T")],
        &[
            r"symbol g{}() : SortT{} [constructor{}()]",
            r"symbol o{}() : SortT{} [constructor{}()]",
            r"symbol p{}() : SortU{} [constructor{}()]",
            r"axiom{R} \equals{SortT{}, R}(o{}(), inj{SortU{}, SortT{}}(p{}())) [symbol-overload{}(o{}(), p{}())]",
        ],
    ))
    .expect("the overload text loads");
    assert!(injection_sources(&overload, "o").is_empty());
    assert_eq!(injection_sources(&overload, "g"), sorts(&["SortU"]));

    // `S < T` and `T < S`: `T` is below `S`, so neither pair is strict; `U < T` still is.
    let cycle = internalize(&injection_text(
        &[("U", "T"), ("S", "T"), ("T", "S")],
        &[r"symbol g{}() : SortT{} []"],
    ))
    .expect("the cyclic text loads");
    assert_eq!(injection_sources(&cycle, "g"), sorts(&["SortU"]));

    let k = internalize(&injection_text(
        &[("U", "K")],
        &[r"symbol g{}() : SortK{} []"],
    ))
    .expect("the SortK text loads");
    assert!(injection_sources(&k, "g").is_empty());
}
