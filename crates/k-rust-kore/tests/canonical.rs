//! `kore::canonical`'s operations on one sentence: leaving out attributes (KB-1), renumbering
//! generated variables (KB-2), and equality modulo both (KB-3).

use k_rust_kore::kore::ast::Sentence;
use k_rust_kore::kore::canonical::{
    alpha_normalize_generated_variables, alpha_normalize_sentence, drop_attributes, equal_modulo,
    normalize_sort_variables, order_connective_operands, renumber_generated_variables,
};
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
use k_rust_kore::kore::printer::Printer;
use k_rust_kore::kore::validity::violations;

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
