//! `kore::canonical`'s operations on one sentence: leaving out attributes (KB-1), renumbering
//! generated variables (KB-2), and equality modulo both (KB-3); and the canonical order of a
//! module's sentences, which keeps its imports first.

use k_rust_kore::kore::ast::{Definition, Sentence};
use k_rust_kore::kore::canonical::{
    alpha_normalize_generated_variables, alpha_normalize_sentence, drop_attributes, equal_modulo,
    normalize_sort_variables, order_connective_operands, order_module_sentences,
    renumber_generated_variables,
};
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
use k_rust_kore::kore::printer::Printer;
use k_rust_kore::kore::validity::{Condition, violations};

fn sentences() -> Vec<Sentence> {
    let definition = parse_definition(include_str!("fixtures/canonical-generated.kore")).unwrap();
    assert_eq!(violations(&definition), []);
    definition.modules.into_iter().next().unwrap().sentences
}

fn printed(sentence: &Sentence) -> String {
    Printer::compact().print_sentence(sentence)
}

/// Two sentences whose generated variables occur in different orders, under different numbers,
/// renumber to one sentence; the attribute keys the caller names are left out, and no other.
#[test]
fn generated_variables_are_renumbered_by_first_occurrence() {
    let sentences = sentences();
    let renumbered = |index: usize| {
        let mut sentence = sentences[index].clone();
        renumber_generated_variables(&mut sentence);
        drop_attributes(&mut sentence, &["label"]);
        sentence
    };
    assert_eq!(renumbered(4), renumbered(5));
    let Sentence::Axiom { pattern, .. } = renumbered(4) else {
        panic!("an axiom")
    };
    assert_eq!(
        *pattern,
        parse_pattern("f{}(Var'Unds'Gen0:SortS{}, Var'Unds'Gen1:SortS{})").unwrap()
    );
    assert!(equal_modulo(&sentences[4], &sentences[5], &["label"]));
    assert!(!equal_modulo(&sentences[4], &sentences[5], &[]));
    assert!(!equal_modulo(&sentences[4], &sentences[5], &["labels"]));
}

/// The renaming is injective: two generated variables stay two, one name at two sorts is two
/// variables, and a variable that is not generated keeps its name.
#[test]
fn renumbering_captures_no_variable() {
    let sentences = sentences();
    assert!(!equal_modulo(&sentences[4], &sentences[6], &["label"]));
    let mut two_sorts = sentences[7].clone();
    renumber_generated_variables(&mut two_sorts);
    assert_eq!(
        printed(&two_sorts),
        "axiom{} g{}(Var'Unds'Gen0:SortS{}, Var'Unds'Gen1:SortT{}) []"
    );
    let mut user = sentences[8].clone();
    renumber_generated_variables(&mut user);
    assert_eq!(
        printed(&user),
        "axiom{} f{}(X:SortS{}, Var'Unds'Gen0:SortS{}) []"
    );
    assert!(!equal_modulo(&sentences[8], &sentences[9], &[]));
}

/// The equality identifies nothing else: adjacent existential binders in another order are
/// another sentence here, though the canonical form commutes them.
#[test]
fn equality_modulo_does_not_commute_binders() {
    let sentences = sentences();
    assert!(!equal_modulo(&sentences[10], &sentences[11], &[]));
    for sentence in &sentences[4..] {
        assert!(equal_modulo(sentence, sentence, &[]));
    }
}

/// The digest's renaming of generated variables to `VarAlpha<n>` gives no generated variable the
/// name of a variable that keeps its own (K writes a K variable `Alpha0` as `VarAlpha0`): the
/// number that name takes is passed over, so the two variables stay two.
#[test]
fn the_digest_renaming_captures_no_variable() {
    let sentences = sentences();
    let mut digested = sentences[12].clone();
    alpha_normalize_generated_variables(&mut digested);
    assert_eq!(
        printed(&digested),
        "axiom{} f{}(VarAlpha0:SortS{}, VarAlpha1:SortS{}) []"
    );
    let mut digested = sentences[8].clone();
    alpha_normalize_generated_variables(&mut digested);
    assert_eq!(
        printed(&digested),
        "axiom{} f{}(X:SortS{}, VarAlpha0:SortS{}) []"
    );
}

/// Past a passed-over number the count goes on, so two generated variables after a kept
/// `VarAlpha1` are `VarAlpha0` and `VarAlpha2`, distinct from each other and from it. The result
/// depends on the sentence alone: another numbering of its generated variables, or a second
/// renaming, gives the same sentence.
#[test]
fn the_digest_renaming_counts_on_past_a_kept_name() {
    let sentences = sentences();
    let digest = |sentence: &Sentence| {
        let mut digested = sentence.clone();
        alpha_normalize_generated_variables(&mut digested);
        digested
    };
    assert_eq!(
        printed(&digest(&sentences[13])),
        "axiom{} f{}(VarAlpha1:SortS{}, f{}(VarAlpha0:SortS{}, VarAlpha2:SortS{})) []"
    );
    assert_eq!(digest(&sentences[13]), digest(&sentences[14]));
    assert_eq!(digest(&sentences[13]), digest(&sentences[13]));
}

/// An owise equation's competitors written in two orders are one sentence once its connectives'
/// operands are ordered (KB-6), and KB-3's equality still tells them apart without that step.
#[test]
fn ordered_operands_make_one_sentence_of_two_disjunct_orders() {
    let definition = parse_definition(include_str!("fixtures/canonical-operands.kore")).unwrap();
    assert_eq!(violations(&definition), []);
    let sentences = &definition.modules[0].sentences;
    let ordered = |index: usize| {
        let mut sentence = sentences[index].clone();
        order_connective_operands(&mut sentence);
        sentence
    };
    assert!(!equal_modulo(&sentences[5], &sentences[6], &[]));
    assert!(equal_modulo(&ordered(5), &ordered(6), &[]));
    assert!(!equal_modulo(&ordered(5), &ordered(7), &[]));
}

/// An equation axiom is keyed on its written form `\implies(P, \equals(f(T), Q))`, `\top` as
/// `P` included (kk:t12-eq-priority-owise): a bare `\equals`, or one whose operands are
/// mirrored, is no equation axiom, neither restricted nor ranked, so the texts have different
/// theories. No canonical step identifies `\implies(\top, φ)` with `φ`, nor `\equals(a, b)`
/// with `\equals(b, a)`, at an axiom's top or in an equation's `\equals`.
#[test]
fn the_written_form_of_an_equation_axiom_is_kept() {
    let text = "[]\nmodule M\n  sort SortS{} []\n  symbol Lblf{}(SortS{}) : SortS{} [function{}()]\n\
        \x20 axiom{R} \\implies{R}(\\top{R}(), \\equals{SortS{}, R}(Lblf{}(X:SortS{}), X:SortS{})) []\n\
        \x20 axiom{R} \\equals{SortS{}, R}(Lblf{}(X:SortS{}), X:SortS{}) []\n\
        \x20 axiom{R} \\implies{R}(\\top{R}(), \\equals{SortS{}, R}(X:SortS{}, Lblf{}(X:SortS{}))) []\n\
        \x20 axiom{R} \\equals{SortS{}, R}(X:SortS{}, Lblf{}(X:SortS{})) []\n\
        endmodule []\n";
    let definition = parse_definition(text).unwrap();
    assert_eq!(violations(&definition), []);
    let sentences = &definition.modules[0].sentences;
    let canonical = |index: usize| {
        let mut sentence = sentences[index].clone();
        normalize_sort_variables(&mut sentence);
        order_connective_operands(&mut sentence);
        alpha_normalize_sentence(&mut sentence);
        sentence
    };
    let written = 2;
    // Bare, mirrored, and both together.
    for other in [3, 4, 5] {
        assert!(
            !equal_modulo(&sentences[written], &sentences[other], &[]),
            "{other}"
        );
        assert!(
            !equal_modulo(&canonical(written), &canonical(other), &[]),
            "{other}"
        );
        assert_ne!(canonical(written), canonical(other), "{other}");
    }
    // The canonical steps do identify a mere renaming, so the pins above are not vacuous.
    let mut renamed = sentences[written].clone();
    let Sentence::Axiom { pattern, .. } = &mut renamed else {
        panic!("an axiom")
    };
    **pattern = parse_pattern(
        "\\implies{R}(\\top{R}(), \\equals{SortS{}, R}(Lblf{}(Y:SortS{}), Y:SortS{}))",
    )
    .unwrap();
    assert_eq!(canonical(written), {
        normalize_sort_variables(&mut renamed);
        order_connective_operands(&mut renamed);
        alpha_normalize_sentence(&mut renamed);
        renamed
    });
}

/// A valid definition whose module `C` imports two earlier modules after declaring a symbol and
/// before stating an axiom; module `A` imports nothing.
const IMPORTING: &str = r"
[]
module A
  sort SortS{} []
  symbol a{}() : SortS{} []
  axiom{R} \top{R}() []
endmodule []
module B
  sort SortT{} []
endmodule []
module C
  import B []
  import A []
  symbol c{}() : SortS{} []
  axiom{R} \bottom{R}() []
endmodule []
";

/// Each sentence keyed by its pretty print at width 100, the key `krs-gate kore-canonicalize`
/// orders by when no normalization separates two sentences.
fn printed_keys(sentences: Vec<Sentence>) -> Vec<(String, Sentence)> {
    let printer = Printer::pretty(100);
    sentences
        .into_iter()
        .map(|sentence| (printer.print_sentence(&sentence), sentence))
        .collect()
}

/// Every module of `definition` with its sentences ordered by `order`.
fn reordered(
    definition: &Definition,
    order: impl Fn(Vec<(String, Sentence)>) -> Vec<Sentence>,
) -> Definition {
    let mut definition = definition.clone();
    for module in &mut definition.modules {
        module.sentences = order(printed_keys(std::mem::take(&mut module.sentences)));
    }
    definition
}

/// Sentences ordered by key alone, as the canonical order was before imports were kept first.
fn by_key_alone(mut keyed: Vec<(String, Sentence)>) -> Vec<Sentence> {
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.into_iter().map(|(_, sentence)| sentence).collect()
}

fn is_import(sentence: &Sentence) -> bool {
    matches!(sentence, Sentence::Import { .. })
}

/// An order by printed form alone puts an `axiom` before an `import`, which makes the text
/// invalid (kk:t415-import-order); the canonical order puts each module's imports first, in
/// their own order by key, and the text it writes is valid.
#[test]
fn the_canonical_sentence_order_keeps_imports_first() {
    let definition = parse_definition(IMPORTING).unwrap();
    assert_eq!(violations(&definition), []);

    let keyed_alone = reordered(&definition, by_key_alone);
    assert!(
        violations(&keyed_alone)
            .iter()
            .any(|violation| violation.condition == Condition::ImportAfterDeclaration),
        "an order by printed form alone puts an axiom before an import"
    );

    let canonical = reordered(&definition, order_module_sentences);
    assert_eq!(violations(&canonical), []);
    let module = &canonical.modules[2];
    let imports = module
        .sentences
        .iter()
        .take_while(|sentence| is_import(sentence))
        .collect::<Vec<_>>();
    assert_eq!(
        imports,
        [
            &Sentence::Import {
                module: "A".to_owned(),
                attributes: Default::default(),
            },
            &Sentence::Import {
                module: "B".to_owned(),
                attributes: Default::default(),
            },
        ]
    );
    // After the imports, the other sentences stand as the order by key alone puts them.
    let others = |definition: &Definition| {
        definition.modules[2]
            .sentences
            .iter()
            .filter(|sentence| !is_import(sentence))
            .cloned()
            .collect::<Vec<_>>()
    };
    assert_eq!(others(&canonical), others(&keyed_alone));

    // The canonical text reads back as the same definition, and is valid as read.
    let printed = Printer::pretty(100).print_definition(&canonical);
    let read_back = parse_definition(&printed).unwrap();
    assert_eq!(violations(&read_back), []);
    assert_eq!(read_back, canonical);
}

/// Ordering the canonical form again changes nothing, in the definition or in its print.
#[test]
fn the_canonical_sentence_order_is_idempotent() {
    let definition = parse_definition(IMPORTING).unwrap();
    let once = reordered(&definition, order_module_sentences);
    let twice = reordered(&once, order_module_sentences);
    assert_eq!(twice, once);
    let printer = Printer::compact();
    assert_eq!(
        printer.print_definition(&twice),
        printer.print_definition(&once)
    );
}

/// A module that imports nothing is ordered as an order by key alone orders it.
#[test]
fn a_module_without_imports_is_ordered_by_key_alone() {
    let definition = parse_definition(IMPORTING).unwrap();
    let canonical = reordered(&definition, order_module_sentences);
    let keyed_alone = reordered(&definition, by_key_alone);
    for position in [0, 1] {
        assert!(!definition.modules[position].sentences.iter().any(is_import));
        assert_eq!(canonical.modules[position], keyed_alone.modules[position]);
    }
}
