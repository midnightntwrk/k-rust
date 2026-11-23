//! The default hook table: the providers [`BackendDefinition::internalize`] loads every
//! definition with, and the context-free evaluations consult (`crate::hook_table`).
//!
//! With the default-on feature `krypto` it holds `k_rust_hooks_krypto`'s provider, which serves
//! the `KRYPTO`, `HASH` and `SECP256K1` hooks (`docs/compatibility.md`, "Cryptographic hooks").
//! Without it the table is empty, and an application of one of those names is one of a hook
//! without an evaluator, as an application of any name no table serves is: an ordinary function
//! where the definition has equations for its symbol, a value the backend does not compute
//! otherwise.
//!
//! [`BackendDefinition::internalize`]: crate::definition::BackendDefinition::internalize

use k_rust_hooks::HookTable;

/// The default table, its providers registered in a table that reserves the host namespaces
/// ([`crate::hook_table::new_table`]).
#[cfg(feature = "krypto")]
pub(crate) fn default_table() -> HookTable {
    let mut table = crate::hook_table::new_table();
    table
        .register(std::sync::Arc::new(k_rust_hooks_krypto::provider()))
        .expect("KRYPTO's provider serves no host namespace and is the table's only provider");
    table
}

/// The default table without `KRYPTO`'s provider: empty.
#[cfg(not(feature = "krypto"))]
pub(crate) fn default_table() -> HookTable {
    crate::hook_table::new_table()
}

#[cfg(all(test, feature = "krypto"))]
mod tests {
    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use crate::builtin::{BuiltinResult, UnsupportedHookReason, evaluate_in_definition};
    use crate::definition::BackendDefinition;
    use crate::hook_table::{default_table_names, new_table};

    /// The names k-rust's crypto contract covers (kink-native's `K_RUST_CRYPTO_CONTRACT_HOOKS`).
    const CRYPTO_CONTRACT_HOOKS: [&str; 20] = [
        "HASH.keccak256",
        "HASH.ripemd160",
        "HASH.sha256",
        "HASH.sha3_256",
        "KRYPTO.bn128add",
        "KRYPTO.bn128ate",
        "KRYPTO.bn128g2valid",
        "KRYPTO.bn128mul",
        "KRYPTO.bn128valid",
        "KRYPTO.ecdsaPubKey",
        "KRYPTO.ecdsaRecover",
        "KRYPTO.keccak256",
        "KRYPTO.keccak256raw",
        "KRYPTO.ripemd160",
        "KRYPTO.ripemd160raw",
        "KRYPTO.sha256",
        "KRYPTO.sha256raw",
        "KRYPTO.sha3256",
        "KRYPTO.sha512_256raw",
        "SECP256K1.ecdsaRecover",
    ];

    #[test]
    fn the_default_table_serves_exactly_the_crypto_contract_names() {
        let mut served: Vec<&str> = default_table_names().collect();
        served.sort_unstable();
        assert_eq!(served, CRYPTO_CONTRACT_HOOKS);
    }

    /// A definition with a symbol hooked to each of the 20 names (`h0` to `h19`, in the order of
    /// [`CRYPTO_CONTRACT_HOOKS`]) and to `KRYPTO.sha3`, a name of a served namespace that no
    /// entry gives, each at the sorts its description names.
    fn definition_source() -> String {
        let signature = |hook: &str| match hook {
            "KRYPTO.bn128add" => "(SortG1Point{}, SortG1Point{}) : SortG1Point{}",
            "KRYPTO.bn128mul" => "(SortG1Point{}, SortInt{}) : SortG1Point{}",
            "KRYPTO.bn128ate" => "(SortList{}, SortList{}) : SortBool{}",
            "KRYPTO.bn128valid" => "(SortG1Point{}) : SortBool{}",
            "KRYPTO.bn128g2valid" => "(SortG2Point{}) : SortBool{}",
            "KRYPTO.ecdsaRecover" | "SECP256K1.ecdsaRecover" => {
                "(SortBytes{}, SortInt{}, SortBytes{}, SortBytes{}) : SortBytes{}"
            }
            hook if hook.ends_with("raw") => "(SortBytes{}) : SortBytes{}",
            _ => "(SortBytes{}) : SortString{}",
        };
        let mut source = String::from(
            r#"[]
            module MAIN
              hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
              hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
              hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
              hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
              sort SortList{} []
              sort SortG1Point{} []
              sort SortG2Point{} []
              symbol g1{}(SortInt{}, SortInt{}) : SortG1Point{} [constructor{}()]
              symbol g2{}(SortInt{}, SortInt{}, SortInt{}, SortInt{}) : SortG2Point{} [constructor{}()]
            "#,
        );
        for (index, hook) in CRYPTO_CONTRACT_HOOKS
            .iter()
            .chain(["KRYPTO.sha3"].iter())
            .enumerate()
        {
            source.push_str(&format!(
                "  hooked-symbol h{index}{{}}{} [function{{}}(), hook{{}}(\"{hook}\")]\n",
                signature(hook)
            ));
        }
        source.push_str("endmodule []");
        source
    }

    /// The application of the symbol hooked to `hook` (number `index`) to literal arguments of its
    /// sorts (list variables for the pairing, whose lists the fixture has no constructors for).
    fn application(index: usize, hook: &str) -> String {
        let int = |value: i64| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let bytes = r#"\dv{SortBytes{}}("abc")"#;
        let g1 = format!("g1{{}}({}, {})", int(1), int(2));
        let arguments = match hook {
            "KRYPTO.bn128add" => format!("{g1}, {g1}"),
            "KRYPTO.bn128mul" => format!("{g1}, {}", int(2)),
            "KRYPTO.bn128ate" => "VarP : SortList{}, VarQ : SortList{}".to_owned(),
            "KRYPTO.bn128valid" => g1,
            "KRYPTO.bn128g2valid" => format!("g2{{}}({0}, {0}, {0}, {0})", int(0)),
            "KRYPTO.ecdsaRecover" | "SECP256K1.ecdsaRecover" => {
                format!("{bytes}, {}, {bytes}, {bytes}", int(27))
            }
            _ => bytes.to_owned(),
        };
        format!("h{index}{{}}({arguments})")
    }

    fn evaluate(definition: &BackendDefinition, index: usize, hook: &str) -> BuiltinResult {
        let pattern = parse_pattern(&application(index, hook)).expect("the application parses");
        let term = definition
            .internalize_term(&pattern, &[])
            .expect("the application internalizes");
        evaluate_in_definition(&term, definition)
            .expect("no stop")
            .expect("no evaluator error")
    }

    /// A definition loaded with an empty table has no provider for the 20 names: each is a hook
    /// without an evaluator, whose application is not evaluated (`NotImplemented`, exactly what
    /// `KRYPTO.sha3`, which no entry gives, is in both definitions), so the simplifier takes its
    /// symbol for an ordinary function where the definition has equations for it. Loaded with the
    /// default table, every one of them is the provider's.
    #[test]
    fn a_definition_with_an_empty_table_treats_the_crypto_names_as_unhooked_functions() {
        let syntax = parse_definition(&definition_source()).expect("the fixture parses");
        let without = BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", new_table())
            .expect("the fixture loads with an empty table");
        let default = BackendDefinition::internalize(&syntax, "MAIN").expect("the fixture loads");
        assert!(without.hook_table().is_empty());
        assert_eq!(without.served_hook_names().count(), 0);
        let unimplemented = BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented);
        for (index, hook) in CRYPTO_CONTRACT_HOOKS.into_iter().enumerate() {
            assert_eq!(evaluate(&without, index, hook), unimplemented, "{hook}");
            assert_ne!(evaluate(&default, index, hook), unimplemented, "{hook}");
        }
        let sha3 = CRYPTO_CONTRACT_HOOKS.len();
        for definition in [&without, &default] {
            assert_eq!(evaluate(definition, sha3, "KRYPTO.sha3"), unimplemented);
        }
    }
}
