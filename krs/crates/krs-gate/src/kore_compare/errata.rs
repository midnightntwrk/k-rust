//! Compiler errata the comparison accepts: a sentence that `k_rust::kore::errata::matching` reads
//! as an erratum in its own definition is left out of that side before anything else is compared.

use std::collections::BTreeMap;

use k_rust::kore::ast::Definition;
use k_rust::kore::errata::matching;

/// The sentences each side left out as compiler errata, counted by the id of the entry that
/// rules each.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct AcceptedErrata {
    /// Reference sentences left out, by erratum id.
    pub reference: BTreeMap<&'static str, usize>,
    /// Native sentences left out, by erratum id.
    pub native: BTreeMap<&'static str, usize>,
}

impl AcceptedErrata {
    /// One `"{side}: accepted as {id}: {count}"` line per side and erratum that left a sentence
    /// out, reference first; none when neither side held an erratum.
    #[must_use]
    pub fn lines(&self) -> Vec<String> {
        [("reference", &self.reference), ("native", &self.native)]
            .into_iter()
            .flat_map(|(side, accepted)| {
                accepted
                    .iter()
                    .map(move |(id, count)| format!("{side}: accepted as {id}: {count}"))
            })
            .collect()
    }
}

/// Leaves out of `definition` each sentence that is a compiler erratum
/// (`k_rust::kore::errata::matching`, read in `definition` itself), and counts them by the
/// id of the entry that rules each. A sentence one side holds and the other leaves out as an
/// erratum is then compared as absent on both; each side's count is printed, so a sentence
/// accepted this way is never silent.
pub(super) fn accept_errata(definition: &mut Definition) -> BTreeMap<&'static str, usize> {
    let mut accepted = BTreeMap::new();
    let errata = definition
        .modules
        .iter()
        .map(|module| {
            module
                .sentences
                .iter()
                .map(|sentence| matching(definition, sentence))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    for (module, errata) in definition.modules.iter_mut().zip(errata) {
        let mut verdicts = errata.into_iter();
        module
            .sentences
            .retain(|_| match verdicts.next().flatten() {
                Some(erratum) => {
                    *accepted.entry(erratum.id()).or_insert(0) += 1;
                    false
                }
                None => true,
            });
    }
    accepted
}

#[cfg(test)]
mod tests {
    use k_rust::kore::ast::{Definition, Sentence};
    use k_rust::kore::parser::parse_definition;
    use k_rust::kore::query::{attribute_string, sentence_attributes};

    use super::super::{CompareError, ComparePolicy, ComparisonReport, compare_definitions};

    /// The fixture's declarations with only its axioms labelled in `labels`: the library Set's
    /// idempotence axiom (`t35`), a cell collection's (`cell-collection`), a `SET.concat` at a sort
    /// without the `SET.Set` hook (`sort-not-hooked-set`) and at a `SET.Set` sort whose element
    /// is not at `SortKItem{}` (`element-not-at-kitem`), and an equation of the library Set's
    /// concatenation that is not idempotence (`two-variables`).
    fn side(labels: &[&str]) -> Definition {
        let mut definition = parse_definition(include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/kore_compare_errata.kore"
        )))
        .unwrap();
        definition.modules[0].sentences.retain(|sentence| {
            !matches!(sentence, Sentence::Axiom { .. })
                || attribute_string(sentence_attributes(sentence), "label")
                    .is_some_and(|label| labels.contains(&label))
        });
        let axioms = definition.modules[0]
            .sentences
            .iter()
            .filter(|sentence| matches!(sentence, Sentence::Axiom { .. }))
            .count();
        assert_eq!(axioms, labels.len(), "every label names one fixture axiom");
        definition
    }

    fn declarations() -> usize {
        side(&[]).modules[0].sentences.len()
    }

    fn compare(reference: &[&str], native: &[&str]) -> Result<ComparisonReport, CompareError> {
        compare_definitions(
            side(reference),
            side(native),
            "ERRATA",
            &ComparePolicy::default(),
        )
    }

    /// The library Set's idempotence axiom on one side only is accepted as kk:t35-set-concat-overlap, and the
    /// two sides compare equal without it.
    #[test]
    fn the_t35_axiom_on_one_side_is_accepted() {
        for (reference, native, line) in [
            (
                &["t35"][..],
                &[][..],
                "reference: accepted as kk:t35-set-concat-overlap: 1",
            ),
            (
                &[][..],
                &["t35"][..],
                "native: accepted as kk:t35-set-concat-overlap: 1",
            ),
        ] {
            let report = compare(reference, native).unwrap();
            assert_eq!(report.errata.lines(), [line]);
            assert_eq!(
                (report.reference_sentences, report.actual_sentences),
                (declarations(), declarations())
            );
        }
    }

    /// The axiom on both sides is left out of both, and each side's count is reported.
    #[test]
    fn the_t35_axiom_on_both_sides_is_left_out_of_both() {
        let report = compare(&["t35"], &["t35"]).unwrap();
        assert_eq!(
            report.errata.lines(),
            [
                "reference: accepted as kk:t35-set-concat-overlap: 1",
                "native: accepted as kk:t35-set-concat-overlap: 1"
            ]
        );
        assert_eq!(
            (report.reference_sentences, report.actual_sentences),
            (declarations(), declarations())
        );
    }

    /// A one-sided sentence that is not the erratum is still exactly one difference: a cell
    /// collection's idempotence axiom (kk:t207 (5) is open), a `SET.concat` idempotence at a
    /// sort that is not the library Set, and any other sentence.
    #[test]
    fn other_one_sided_sentences_still_differ() {
        let n = declarations();
        for label in [
            "cell-collection",
            "sort-not-hooked-set",
            "element-not-at-kitem",
            "two-variables",
        ] {
            for (reference, native, expected) in [
                (
                    &[label][..],
                    &[][..],
                    format!(
                        "KORE sentence multisets differ: reference={}, native={n}, missing=1, extra=0",
                        n + 1
                    ),
                ),
                (
                    &[][..],
                    &[label][..],
                    format!(
                        "KORE sentence multisets differ: reference={n}, native={}, missing=0, extra=1",
                        n + 1
                    ),
                ),
            ] {
                let error = compare(reference, native).unwrap_err();
                assert_eq!(
                    error.to_string().lines().next(),
                    Some(expected.as_str()),
                    "{label}"
                );
                assert!(error.errata().lines().is_empty(), "{label}");
            }
        }
    }

    /// Beside an accepted t35 axiom, a cell collection's idempotence axiom on the same side is
    /// still the one difference, and the failure still carries the acceptance.
    #[test]
    fn a_cell_collection_axiom_beside_the_erratum_still_differs() {
        let n = declarations();
        let error = compare(&["t35", "cell-collection"], &[]).unwrap_err();
        assert_eq!(
            error.to_string().lines().next(),
            Some(
                format!(
                    "KORE sentence multisets differ: reference={}, native={n}, missing=1, extra=0",
                    n + 1
                )
                .as_str()
            )
        );
        assert_eq!(
            error.errata().lines(),
            ["reference: accepted as kk:t35-set-concat-overlap: 1"]
        );
    }
}
