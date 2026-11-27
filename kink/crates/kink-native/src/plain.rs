//! The plain-symbol withhold: no verdict is drawn from a definition that declares a plain symbol
//! without a written one-value fact, until k-rust's ticket [`PLAIN_ONE_VALUE_TICKET`] lands.
//!
//! A plain symbol (k-rust `SymbolType::Plain`: no `constructor`, `sortInjection`, `function`,
//! `functional`, `macro` or `alias`) denotes a relation. An application of it has exactly one
//! value only where a written sentence of the definition states so (form F1,
//! `\exists{R}(V:S, \equals{S, R}(V:S, f(X1, ..., Xn)))`), and k-rust's
//! `SymbolAttributes::exactly_one_value` gives exactly that stated fact for such a symbol. Where no
//! sentence states it, an application may have no value or several. Every step that relies on an
//! application being one value is then unjustified: `f(a) ==Int f(a)` is not valid when `f(a)`
//! has two values, and duplicating `f(a)` on a right-hand side is not the same term twice. Some
//! places in k-rust still read every plain application as one value (the SMT abstraction, the
//! one-state check of a step, a term-level equality, the duplication of a matched subterm), so a
//! run over such a definition may take a step its theory does not justify, and the end of the run
//! need not show that it did. kink therefore admits no such definition, baseline or mutant: the
//! baseline is refused at admission and a mutant is `not-admitted`, both with reason
//! [`PLAIN_ONE_VALUE_REASON`].
//!
//! A plain symbol with a stated one-value fact is admitted: every application of it is one value
//! by the definition's own sentence, which is what those places assume. Constructors and
//! functions are never in the class: their one-value reading is an attribute reading, not the
//! assumption at issue.
//!
//! The withhold is temporary ([`plain_one_value_detail`] names its expiry): it goes when k-rust's
//! ticket lands and k-rust confirms its plain closed-world audit.

use std::collections::BTreeSet;

use k_rust_backend::definition::BackendDefinition;

/// The refusal reason of a definition with a plain symbol that has no stated one-value fact
/// ([`plain_without_one_value`]): the baseline's admission refusal and a mutant's `not-admitted`
/// reason alike.
pub const PLAIN_ONE_VALUE_REASON: &str = "plain-one-value";

/// The k-rust ticket whose landing ends the withhold: it removes the places that read every
/// plain application as one value.
pub const PLAIN_ONE_VALUE_TICKET: &str = "krust-plain-one-value-assumptions";

/// The KORE names of `definition`'s symbols that are plain and have no written sentence stating
/// that each application has exactly one value, sorted; empty when kink may draw verdicts from it.
///
/// This is the single predicate of the withhold: every admission that refuses with
/// [`PLAIN_ONE_VALUE_REASON`] calls it.
#[must_use]
pub fn plain_without_one_value(definition: &BackendDefinition) -> Vec<String> {
    definition
        .symbols()
        .iter()
        .filter(|(_, symbol)| {
            symbol.attributes.is_plain() && !symbol.attributes.exactly_one_value()
        })
        .map(|(name, _)| name.to_string())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

/// The detail of a [`PLAIN_ONE_VALUE_REASON`] refusal of a definition whose symbols `symbols`
/// ([`plain_without_one_value`], non-empty) are in the class: each symbol, why no verdict is
/// drawn, the k-rust ticket and when the refusal goes.
#[must_use]
pub fn plain_one_value_detail(symbols: &[String]) -> String {
    format!(
        "the definition declares the plain symbol(s) {} with no written sentence stating that \
         each application has exactly one value (form F1, `\\exists V. V = f(X1, ..., Xn)`), \
         while k-rust still reads every plain application as one value in places (ticket \
         {PLAIN_ONE_VALUE_TICKET}), so a run over it may take a step the definition does not \
         justify and kink draws no verdict from it. The refusal goes when \
         {PLAIN_ONE_VALUE_TICKET} lands and k-rust confirms its plain closed-world audit; after \
         that, symbols whose reading is decided are compared under it, and those under an \
         unrecorded reading (kk:t464 `total` alone, kk:t493 `injective` alone) get universal \
         answers only until their registry rows land",
        symbols.join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::plain_without_one_value;
    use k_rust::kore::parser::parse_definition;
    use k_rust_backend::definition::BackendDefinition;

    fn definition(source: &str) -> BackendDefinition {
        BackendDefinition::internalize(&parse_definition(source).expect("KORE"), "MAIN")
            .expect("definition")
    }

    /// Plain symbols without a stated one-value fact are named, sorted, `anywhere` or not; a
    /// constructor, a total function and a partial function are not.
    #[test]
    fn plain_symbols_without_a_one_value_fact_are_named() {
        let named = plain_without_one_value(&definition(
            r"[]
            module MAIN
                sort SortNat{} []
                symbol Lblz{}() : SortNat{} [constructor{}()]
                symbol Lbls{}(SortNat{}) : SortNat{} [constructor{}()]
                symbol Lblplainanywhere{}(SortNat{}) : SortNat{} [anywhere{}()]
                symbol Lblplain{}(SortNat{}) : SortNat{} []
                symbol LbltotalAlone{}(SortNat{}) : SortNat{} [total{}()]
                symbol Lbltotal{}(SortNat{}) : SortNat{} [function{}(), total{}()]
                symbol Lblpartial{}(SortNat{}) : SortNat{} [function{}()]
            endmodule []",
        ));
        assert_eq!(named, ["Lblplain", "Lblplainanywhere", "LbltotalAlone"]);
    }

    /// A plain symbol whose one value a written sentence states (form F1) is admitted, as is a
    /// definition of constructors and functions only.
    #[test]
    fn a_stated_one_value_fact_admits_a_plain_symbol() {
        let stated = definition(
            r"[]
            module MAIN
                sort SortNat{} []
                symbol Lblz{}() : SortNat{} [constructor{}()]
                symbol Lblplain{}(SortNat{}) : SortNat{} []
                symbol Lblc{}() : SortNat{} []
                axiom{R} \exists{R}(V:SortNat{}, \equals{SortNat{}, R}(V:SortNat{},
                    Lblplain{}(X:SortNat{}))) []
                axiom{R} \exists{R}(V:SortNat{}, \equals{SortNat{}, R}(V:SortNat{}, Lblc{}())) []
            endmodule []",
        );
        assert!(stated.symbols()["Lblplain"].attributes.is_plain());
        assert!(stated.symbols()["Lblc"].attributes.is_plain());
        assert_eq!(plain_without_one_value(&stated), Vec::<String>::new());
        let free = definition(
            r"[]
            module MAIN
                sort SortNat{} []
                symbol Lblz{}() : SortNat{} [constructor{}()]
                symbol Lbls{}(SortNat{}) : SortNat{} [constructor{}()]
                symbol Lblf{}(SortNat{}) : SortNat{} [function{}(), total{}()]
                symbol Lblg{}(SortNat{}) : SortNat{} [function{}()]
            endmodule []",
        );
        assert_eq!(plain_without_one_value(&free), Vec::<String>::new());
    }
}
