//! The fact reader (`stated_facts`): each form, the variants that state the same sentence, and
//! the variants that state a weaker one, each labelled in the fixture with the case it is.

use k_rust_kore::kore::ast::{Definition, Sentence, Sort};
use k_rust_kore::kore::errata::{Declarations, Erratum, matching_in};
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::query::{attribute_string, sentence_attributes};
use k_rust_kore::kore::silence::Silence;
use k_rust_kore::kore::stated_facts::{
    StatedFact, passed_silence, stated_fact, stated_facts, stated_facts_of,
};

fn definition() -> Definition {
    parse_definition(include_str!("fixtures/stated-facts.kore")).unwrap()
}

/// The fact each labelled axiom of the fixture states.
fn facts_by_label(definition: &Definition) -> Vec<(String, Option<StatedFact>)> {
    let declarations = Declarations::indexed(definition);
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter(|sentence| matches!(sentence, Sentence::Axiom { .. }))
        .map(|sentence| {
            let label = attribute_string(sentence_attributes(sentence), "label").unwrap();
            (label.to_owned(), stated_fact(&declarations, sentence))
        })
        .collect()
}

fn fact(definition: &Definition, label: &str) -> Option<StatedFact> {
    facts_by_label(definition)
        .into_iter()
        .find(|(found, _)| found == label)
        .unwrap_or_else(|| panic!("{label} is a case of the fixture"))
        .1
}

fn one_value(name: &str) -> Option<StatedFact> {
    Some(StatedFact::OneValue(name.to_owned()))
}

fn sort(name: &str, arguments: Vec<Sort>) -> Sort {
    Sort::Application {
        name: name.to_owned(),
        arguments,
    }
}

fn variable(name: &str) -> Sort {
    Sort::Variable(name.to_owned())
}

/// An F1 written at one instance states one value at that instance and at no other: `pin` at
/// `SortS{}` but not at `SortT{}`, nor at a sort variable of the caller, which may be any sort.
/// The contrast `par`, written at every instance as well, has one value at each, so the instance
/// written is the cause. A partial instance `SortL{P}` covers each `SortL{_}`, and `pair{P, P}`
/// the instances with equal sort arguments.
#[test]
fn an_instance_limited_f1_states_one_value_at_its_instances_only() {
    let facts = stated_facts(&definition(), "MAIN");
    let (s, t) = (sort("SortS", vec![]), sort("SortT", vec![]));
    assert!(facts.one_value_at("pin", std::slice::from_ref(&s)));
    assert!(!facts.one_value_at("pin", std::slice::from_ref(&t)));
    assert!(!facts.one_value_at("pin", &[variable("Q")]));
    assert!(!facts.one_value("pin"));
    assert!(facts.one_value_at("par", std::slice::from_ref(&t)));
    assert!(facts.one_value_at("par", &[variable("Q")]));
    assert!(facts.one_value_at("pinl", &[sort("SortL", vec![t.clone()])]));
    assert!(facts.one_value_at("pinl", &[sort("SortL", vec![variable("Q")])]));
    assert!(!facts.one_value_at("pinl", std::slice::from_ref(&s)));
    assert!(facts.one_value_at("pair", &[s.clone(), s.clone()]));
    assert!(!facts.one_value_at("pair", &[s, t]));
}

#[test]
fn each_form_and_its_same_sentence_variants_are_read() {
    let definition = definition();
    assert_eq!(fact(&definition, "f1"), one_value("a"));
    // A parametric axiom holds at every instance of its sort variables: written at `par{P}` for
    // its own `P`, it states one value at every instance of `par`. Written at one instance
    // (`f1-parametric`, `par{SortS{}}`), or at some of them (`SortL{P}`, or `P` at two
    // positions), it states one value at the instances written, and is read as such
    // (kk:t454 (3); the a8 ruling of 2026-12-01).
    assert_eq!(fact(&definition, "f1-every-instance"), one_value("par"));
    let one_value_at = |name: &str, sort_arguments: Vec<Sort>| {
        Some(StatedFact::OneValueAt {
            symbol: name.to_owned(),
            sort_arguments,
        })
    };
    assert_eq!(
        fact(&definition, "f1-parametric"),
        one_value_at("par", vec![sort("SortS", vec![])])
    );
    assert_eq!(
        fact(&definition, "f1-ground-instance"),
        one_value_at("pin", vec![sort("SortS", vec![])])
    );
    assert_eq!(
        fact(&definition, "f1-partial-instance"),
        one_value_at("pinl", vec![sort("SortL", vec![variable("P")])])
    );
    assert_eq!(
        fact(&definition, "f1-repeated-sort-variable"),
        one_value_at("pair", vec![variable("P"), variable("P")])
    );
    assert_eq!(fact(&definition, "f1-swapped-renamed"), one_value("g"));
    // An axiom's free variables are read at every valuation, so \forall over the application's
    // own argument variables states the same sentence (introduction-to-matching-logic.tex:960-964
    // writes the functional axiom so).
    assert_eq!(fact(&definition, "f1-forall"), one_value("n"));
    assert_eq!(fact(&definition, "f1-forall-two"), one_value("h"));
    assert_eq!(fact(&definition, "f1-with-attributes"), one_value("h"));
    let apart = |f: &str, g: &str| Some(StatedFact::Apart(f.to_owned(), g.to_owned()));
    assert_eq!(fact(&definition, "f2"), apart("a", "b"));
    assert_eq!(fact(&definition, "f2-with-constructor"), apart("g", "c"));
    assert_eq!(fact(&definition, "f2-swapped"), apart("d", "g"));
    let one_way = |f: &str| Some(StatedFact::OneWay(f.to_owned()));
    assert_eq!(fact(&definition, "f3"), one_way("k"));
    assert_eq!(fact(&definition, "f3-inner-swapped"), one_way("h"));
}

/// A variant that states a weaker sentence, or an equivalent spelling outside the forms, states
/// no fact; each differs from a read case only in the cause named.
#[test]
fn weaker_and_unread_variants_state_no_fact() {
    let definition = definition();
    for label in [
        "f1-repeated-variable",
        "f1-argument-not-variable",
        "f1-argument-is-v",
        "f1-set-variable",
        "f1-other-variable",
        "f1-undeclared-sort-variable",
        "f1-forall-other-variable",
        "f1-forall-other-sort",
        "f1-forall-binds-v",
        "f1-forall-twice",
        "f2-forall",
        "f2-shared-variable",
        "f2-same-symbol",
        "f2-three-conjuncts",
        "f2-as-implies-bottom",
        "f3-wrong-pairing",
        "f3-shared-variable",
        "f3-other-result",
    ] {
        assert_eq!(fact(&definition, label), None, "{label}");
    }
}

/// A sentence carrying `simplification{}()` is a claim and states no fact; the same form
/// without it is read (`f1`, `f2`), so the attribute is the cause.
#[test]
fn a_simplification_sentence_states_no_fact() {
    let definition = definition();
    assert_eq!(fact(&definition, "f1-simplification"), None);
    assert_eq!(fact(&definition, "f2-simplification"), None);
    let mut without = definition.clone();
    for sentence in without
        .modules
        .iter_mut()
        .flat_map(|module| &mut module.sentences)
    {
        if let Sentence::Axiom { attributes, .. } = sentence {
            attributes.0.retain(|attribute| {
                !matches!(attribute, k_rust_kore::kore::ast::Pattern::Application { symbol, .. }
                    if symbol.name == "simplification")
            });
        }
    }
    assert_eq!(fact(&without, "f1-simplification"), one_value("r"));
    assert_eq!(
        fact(&without, "f2-simplification"),
        Some(StatedFact::Apart("q".to_owned(), "z".to_owned()))
    );
}

/// kk:t100-ctor-unit's errata forms at `plus`, which carries `unit{}(e())`, state no fact; with
/// the unit attribute taken off the declaration the same sentences are read.
#[test]
fn an_erratum_states_no_fact() {
    let definition = definition();
    assert_eq!(fact(&definition, "f2-erratum"), None);
    assert_eq!(fact(&definition, "f3-erratum"), None);
    let mut without = definition.clone();
    for sentence in without
        .modules
        .iter_mut()
        .flat_map(|module| &mut module.sentences)
    {
        if let Sentence::SymbolDeclaration {
            symbol, attributes, ..
        } = sentence
            && symbol.name == "plus"
        {
            attributes.0.clear();
        }
    }
    assert_eq!(
        fact(&without, "f2-erratum"),
        Some(StatedFact::Apart("plus".to_owned(), "z".to_owned()))
    );
    assert_eq!(
        fact(&without, "f3-erratum"),
        Some(StatedFact::OneWay("plus".to_owned()))
    );
}

/// What the frontend's errata pass and the fact reader do with the sentence labelled `label` of
/// `definition` (errata-unit.kore, whose `Lblplus` carries `unit{}(Lbl'Stop'E{}())`, unless the
/// caller changed it): the erratum it matches (a matched sentence is left out of the text), the
/// fact it states, and the named silence the reader passes it at.
fn at_the_unit_symbol_of(
    definition: &Definition,
    label: &str,
) -> (Option<Erratum>, Option<StatedFact>, Option<Silence>) {
    let declarations = Declarations::indexed(definition);
    let sentence = definition.modules[0]
        .sentences
        .iter()
        .find(|sentence| attribute_string(sentence_attributes(sentence), "label") == Some(label))
        .unwrap_or_else(|| panic!("{label} is a case of errata-unit.kore"));
    (
        matching_in(&declarations, sentence),
        stated_fact(&declarations, sentence),
        passed_silence(&declarations, sentence),
    )
}

fn errata_unit() -> Definition {
    parse_definition(include_str!("fixtures/errata-unit.kore")).unwrap()
}

fn at_the_unit_symbol(label: &str) -> (Option<Erratum>, Option<StatedFact>, Option<Silence>) {
    at_the_unit_symbol_of(&errata_unit(), label)
}

/// kk:t100-ctor-unit's erratum is its exact form, which writes the axiom with no sort parameter.
/// The same apartness of `Lblplus` and `Lblx` written as an axiom with a sort parameter is
/// outside that form, and no ruling says what it states beside the unit law: the reader passes
/// it at the named silence, neither reading it as the apartness nor leaving it out, and the table
/// registers its position. The cause is the unit symbol: with `unit{}()` taken off `Lblplus`'s
/// declaration the same sentence is read as the apartness, at no silence. The exact form,
/// differing from the variant only in the parameter, is the erratum: left out, it states no fact
/// and stands at no silence.
#[test]
fn a_unit_symbols_apartness_under_an_axiom_sort_parameter_is_a_named_silence() {
    assert_eq!(
        at_the_unit_symbol("a-sort-parameter"),
        (
            None,
            None,
            Some(Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS)
        )
    );
    let definition = errata_unit();
    let declarations = Declarations::indexed(&definition);
    let reading = stated_facts_of(&declarations, &definition.modules);
    let variant = definition.modules[0]
        .sentences
        .iter()
        .position(|sentence| {
            attribute_string(sentence_attributes(sentence), "label") == Some("a-sort-parameter")
        })
        .unwrap();
    assert_eq!(
        reading.passed,
        [(
            ("ERRATA-UNIT", variant),
            Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS
        )]
    );
    assert!(!reading.read.contains(&("ERRATA-UNIT", variant)));
    assert!(!reading.facts.apart("Lblplus", "Lblx"));

    let mut without_unit = errata_unit();
    for sentence in &mut without_unit.modules[0].sentences {
        if let Sentence::SymbolDeclaration {
            symbol, attributes, ..
        } = sentence
            && symbol.name == "Lblplus"
        {
            attributes.0.clear();
        }
    }
    assert_eq!(
        at_the_unit_symbol_of(&without_unit, "a-sort-parameter"),
        (
            None,
            Some(StatedFact::Apart("Lblplus".to_owned(), "Lblx".to_owned())),
            None
        )
    );
    assert_eq!(at_the_unit_symbol("a"), (Some(Erratum::T100), None, None));
}

/// kk:t100-ctor-unit's erratum is its exact form, whose inner conjunctions pair the arguments in
/// the order the outer one pairs the applications. The one-way sentence of `Lblplus` with one
/// inner pair exchanged is outside that form: a sentence the text writes, the same one way up to
/// `\and`'s operand order, so it is kept and read. The exact form, differing from it only in that
/// pair, is the erratum: left out, it states no fact.
#[test]
fn a_unit_symbols_one_way_with_an_inner_pair_exchanged_is_read() {
    assert_eq!(
        at_the_unit_symbol("b-one-inner-pair-exchanged"),
        (None, Some(StatedFact::OneWay("Lblplus".to_owned())), None)
    );
    assert_eq!(at_the_unit_symbol("b"), (Some(Erratum::T100), None, None));
}

/// The table of a module holds the facts of its sentences and of the modules it imports, and
/// not of a module it does not import; apartness is symmetric; a symbol of no argument is one
/// way with no sentence, and one of an argument only by F3.
#[test]
fn the_table_reads_a_module_and_its_imports() {
    let definition = definition();
    let facts = stated_facts(&definition, "MAIN");
    assert!(facts.one_value("a") && facts.one_value("g") && facts.one_value("h"));
    assert!(facts.one_value("imported"), "BASE is imported");
    assert!(!facts.one_value("unread"), "UNREAD is not imported");
    assert!(stated_facts(&definition, "UNREAD").one_value("unread"));
    assert!(!facts.one_value("b") && !facts.one_value("r"));
    assert!(facts.one_value("n"), "F1 under \\forall");
    assert!(facts.apart("a", "b") && facts.apart("b", "a"));
    assert!(!facts.apart("a", "c"));
    assert_eq!(
        facts.apart_from("g").into_iter().collect::<Vec<_>>(),
        ["c", "d"]
    );
    assert!(facts.one_way("k") && facts.one_way("h"));
    assert!(facts.one_way("a"), "a symbol of no argument");
    assert!(!facts.one_way("m"), "m has an argument and no F3");
    assert!(!facts.one_way("par"));
    assert_eq!(
        stated_facts(&definition, "NO-SUCH-MODULE"),
        Default::default()
    );
}
