//! Which hooks the evaluator applies: [`evaluates_with`]; a responsibility, not an algorithm; no
//! counter of its own, no worklist.
//!
//! The simplifier evaluates a hooked application by its builtin before any equation, and applies
//! the symbol's equations only where the builtin gives no value (`simplify.rs`). A hook whose
//! builtin takes no step on any arguments (the dispatch answers `NotImplemented` by its name) is
//! read through its equations alone: they are its meaning in the theory the backend reads. A hook
//! whose builtin takes some step makes each equation at its symbol an axiom about the builtin's
//! values, which the critical-pair check pairs with the hook's written meaning
//! (`confluence/hooks.rs`).
//!
//! A hook outside the backend's own namespaces is evaluated by the hook table the definition is
//! loaded with (`crate::hook_table`), and only by an entry of it: which of those the evaluator
//! applies is the set of names the table's entries serve, not a list kept here and not the
//! namespaces the table serves. Every reader asks the definition's own table
//! ([`BackendDefinition::evaluates_hook`]), so a definition loaded with a table of its own is
//! judged by that table, never by the default one.

use k_rust_hooks::HookTable;

use crate::{
    builtin::{BuiltinResult, UnsupportedHookReason},
    definition::BackendDefinition,
    hook_table::HOST_NAMESPACES,
    term::{Sort, Term, Variable, names::HookName},
};

/// The hooks of the backend's own namespaces that the dispatch answers `NotImplemented` by name: no
/// builtin step exists at them. (`FLOAT.atan2` reads its operands first: at two formats it is the
/// open point float-arith-mixed-formats, which gives no value either, so no equation at its
/// symbol is an axiom about a builtin's values; `float::arctangent`. It and the seven unary
/// `FLOAT` hooks listed (sin, atan, log, tan, asin, acos, exponent) also read a NaN
/// operand, where no sentence states a value, and answer the declaration
/// reading there, the application left unevaluated, which gives no value either;
/// `float::undescribed_unary`, `builtin::declaration_reading`. At an irrational value sin, atan,
/// log, tan, asin, acos and atan2 read their rounding rows, whose `nearest-even` leaves the
/// application unevaluated with a value krust does not compute (`ValueUncomputed`), and where
/// the value is a zero whose sign the text does not state the application is left unevaluated
/// too: no value either. `FLOAT.pow` is not listed:
/// at one format it takes the step kk:t535-float-pow-exact states, `float::power`; nor are
/// `FLOAT.exp` and `FLOAT.cos`, which give 1.0 at a zero of binary64
/// (kk:t725-float-exp-sin-cos-atan (3)).)
/// Each is checked against the dispatch
/// (`every_hook_of_the_builtin_modules_agrees_with_the_dispatch`).
const NOT_EVALUATED: &[&str] = &[
    "FLOAT.acos",
    "FLOAT.asin",
    "FLOAT.atan",
    "FLOAT.atan2",
    "FLOAT.exponent",
    "FLOAT.log",
    "FLOAT.sin",
    "FLOAT.tan",
    "INT.rand",
    "INT.srand",
    "IO.accept",
    "IO.close",
    "IO.lock",
    "IO.log",
    "IO.mkstemp",
    "IO.open",
    "IO.remove",
    "IO.seek",
    "IO.seekEnd",
    "IO.shutdownWrite",
    "IO.system",
    "IO.tell",
    "IO.time",
    "IO.traceTerm",
    "IO.unlock",
    "LIST.fill",
    "LIST.push",
    // `Bytes2MInt` and `signExtendMInt` are described by no sentence of K's text
    // (kk:t473-mint-bytes-conversion (3), kk:t563-mint-sext (3)): declared `total`, each has one
    // value none names, which the application left unevaluated already is. An evaluator would
    // only ever leave it so, and would make every equation at their symbols an axiom about a
    // builtin's values with no written meaning to pair it with (`confluence/hooks.rs`).
    "MINT.bytes2MInt",
    "MINT.literal",
    "MINT.sext",
    "STRING.category",
    "STRING.directionality",
    "STRING.findChar",
    "STRING.floatFormat",
    "STRING.replace",
    "STRING.replaceFirst",
    "STRING.rfindChar",
    "STRING.uuid",
    "SUBSTITUTION.substMany",
];

/// Whether the evaluator takes a step at some application of `hook` in a definition loaded with
/// `table`. A hook of one of the backend's own namespaces ([`HOST_NAMESPACES`]) is the backend's
/// dispatch's, which a table never serves: it takes a step unless the dispatch answers
/// `NotImplemented` for its name. Any other hook takes a step only through an entry of `table`:
/// it reads as evaluated exactly when an entry serves its name (an alias included). A hook
/// without a namespace takes no step.
///
/// The answer is exact outside the host namespaces, not an over-approximation: the evaluation
/// route (`hook_table::evaluate`) applies an entry when one serves the name, answers
/// `NotImplemented` for any other name of a namespace the table serves, and leaves the name of a
/// namespace the table does not serve to the dispatch's match, which has no arm outside the host
/// namespaces. So a
/// name of a served namespace that no entry gives (`KRYPTO.sha512` under the default table) has
/// no evaluator: the simplifier reads its symbol through its equations alone, and those
/// equations are its meaning, as for any unhooked function, not axioms about a builtin's values.
/// Answering `false` for a hook that takes a step would leave its equations unchecked against the
/// builtin; answering `true` for one that takes none would state that a builtin decides it and
/// report each of its equations for lacking a written meaning.
#[must_use]
pub(crate) fn evaluates_with(table: &HookTable, hook: &str) -> bool {
    let Some(name) = HookName::parse(hook) else {
        return false;
    };
    if HOST_NAMESPACES.contains(&name.namespace) {
        !NOT_EVALUATED.contains(&hook)
    } else {
        table.lookup(hook).is_some()
    }
}

/// [`evaluates_with`] the default table (`crate::hook_table::default_table`), for a reader with
/// no definition at hand ([`dispatches_by_default`]). Every reader that has a definition asks the
/// table it is loaded with ([`BackendDefinition::evaluates_hook`]), since a definition's own
/// table may serve more.
#[must_use]
fn evaluates_by_default(hook: &str) -> bool {
    evaluates_with(crate::hook_table::context_free().table(), hook)
}

/// [`evaluates_by_default`], under the name the tests use.
#[cfg(test)]
#[must_use]
pub(crate) fn evaluates(hook: &str) -> bool {
    evaluates_by_default(hook)
}

/// The console hooks evaluated only inside an execution, which has the console: outside one
/// the dispatch declines them as `NotImplemented` (`execution_context`).
const IN_EXECUTION: [&str; 4] = ["IO.getc", "IO.read", "IO.putc", "IO.write"];

/// Whether the dispatch, outside an execution, answers anything but `NotImplemented` for an
/// application of `hook` to fresh variables of some arity up to five: an implemented hook reads
/// its arguments (answering `NotApplicable` or an arity error), an unimplemented one is refused
/// by name whatever its arguments. A panic there is no refusal by name: the dispatch has a
/// builtin at the name, which reached its arguments.
fn dispatched(hook: &str) -> bool {
    (0..=5).any(|arity| {
        let arguments = (0..arity)
            .map(|index| {
                Term::variable(Variable::new(format!("X{index}"), Sort::simple("SortInt")))
            })
            .collect::<Vec<_>>();
        let answer = std::panic::catch_unwind(|| super::evaluate_hook(hook, &arguments));
        !matches!(
            answer,
            Ok(Ok(Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::NotImplemented
            ))))
        )
    })
}

/// Whether the backend's dispatch evaluates `hook` under the default hook table: it takes a
/// step at some application of a symbol hooked so ([`evaluates_by_default`]), and the dispatch
/// itself has a builtin at the name, inside an execution for a console hook and outside one for
/// every other. The second condition is the dispatch's own answer, asked at fresh arguments, so
/// a string the evaluator would assume a step at but the dispatch refuses by name, such as a
/// sort's hook (`INT.Int`), is not dispatched. For a reader with no definition at hand, as a hook
/// census is (the napi binding's `hookParts`).
#[must_use]
pub fn dispatches_by_default(hook: &str) -> bool {
    evaluates_by_default(hook) && (IN_EXECUTION.contains(&hook) || dispatched(hook))
}

impl BackendDefinition {
    /// Whether the evaluator takes a step at some application of `hook` in this definition:
    /// [`evaluates_with`] the table the definition is loaded with.
    #[must_use]
    pub(crate) fn evaluates_hook(&self, hook: &str) -> bool {
        evaluates_with(self.hook_table(), hook)
    }
}

#[cfg(test)]
mod tests {
    use std::{collections::BTreeSet, sync::Arc};

    use k_rust_hooks::{
        BuiltinSort, Entry, FnEntry, FnProvider, HookTable, Kind, Outcome, Reading, StopPoll,
        Stopped, Value,
    };
    use k_rust_kore::kore::parser::parse_definition;

    use super::{IN_EXECUTION, NOT_EVALUATED, dispatched, evaluates, evaluates_with};
    use crate::{definition::BackendDefinition, hook_table::new_table};

    /// The hooks the builtin modules shipped with k-rust declare (`hook(NAMESPACE.name)`).
    fn declared_hooks() -> BTreeSet<String> {
        let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../k-rust/builtin");
        let mut hooks = BTreeSet::new();
        for entry in std::fs::read_dir(&directory).expect("the builtin directory") {
            let path = entry.expect("an entry").path();
            if path.extension().is_none_or(|extension| extension != "md") {
                continue;
            }
            let text = std::fs::read_to_string(&path).expect("a builtin module");
            for (index, _) in text.match_indices("hook(") {
                // `smt-hook(...)` names an SMT-LIB operator, not a builtin.
                if text[..index].ends_with('-') {
                    continue;
                }
                let rest = &text[index + "hook(".len()..];
                let Some(end) = rest.find(')') else { continue };
                let name = rest[..end].trim();
                if name.contains('.')
                    && name.chars().all(|character| {
                        character.is_ascii_alphanumeric() || "._".contains(character)
                    })
                {
                    // A sort's hook (`INT.Int`, `MINT.MInt`) names its domain, not a function.
                    let (_, operation) = name.split_once('.').expect("a namespace");
                    let sort = operation
                        .starts_with(|character: char| character.is_ascii_uppercase())
                        && !operation.contains(|character: char| character.is_ascii_digit());
                    if !sort {
                        hooks.insert(name.to_owned());
                    }
                }
            }
        }
        hooks
    }

    #[test]
    fn every_hook_of_the_builtin_modules_agrees_with_the_dispatch() {
        let mut disagreements = Vec::new();
        let mut unevaluated = Vec::new();
        for hook in declared_hooks() {
            let expected = dispatched(&hook) || IN_EXECUTION.contains(&hook.as_str());
            if !expected {
                unevaluated.push(hook.clone());
            }
            if evaluates(&hook) != expected {
                disagreements.push(format!(
                    "{hook}: evaluates {}, the dispatch {expected}",
                    evaluates(&hook)
                ));
            }
        }
        for hook in NOT_EVALUATED {
            if dispatched(hook) {
                disagreements.push(format!("{hook} is listed unevaluated but is dispatched"));
            }
        }
        assert!(
            disagreements.is_empty(),
            "{}\nunevaluated: {unevaluated:?}",
            disagreements.join("\n")
        );
    }

    #[test]
    fn the_console_hooks_are_listed_as_dispatched_names() {
        for hook in IN_EXECUTION {
            assert!(evaluates(hook), "{hook}");
        }
    }

    fn zero(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Value(Value::Int(0.into())))
    }

    /// A table whose one provider serves the namespace `TOY`, which no host namespace or default
    /// provider names, with the one entry `TOY.zero`.
    fn toy_table() -> HookTable {
        let mut table = new_table();
        table
            .register(Arc::new(
                FnProvider::new(
                    "toy",
                    ["TOY"],
                    [FnEntry::new(
                        Entry::new("TOY.zero", vec![], Kind::Sort(BuiltinSort::Int)),
                        zero,
                    )],
                )
                .expect("the toy manifest is valid"),
            ))
            .expect("TOY is no host namespace");
        table
    }

    /// Names an entry of the default table serves when built with the feature `krypto`, a
    /// `KRYPTO` spelling and two aliases.
    const SERVED_CRYPTO: [&str; 3] = ["KRYPTO.sha256", "HASH.keccak256", "SECP256K1.ecdsaRecover"];

    /// Names of the namespaces the default table serves that no entry of it gives: the
    /// capability inventory's unsupported crypto hooks (`hook-capabilities.toml`, `[crypto]`),
    /// which hold every hook `krypto.md` declares beyond the provider's.
    const UNSERVED_CRYPTO: [&str; 25] = [
        "KRYPTO.sha512",
        "KRYPTO.sha512_256",
        "KRYPTO.sha3",
        "KRYPTO.blake2compress",
        "KRYPTO.sha512raw",
        "KRYPTO.sha3raw",
        "KRYPTO.ecdsaSign",
        "KRYPTO.verifyKZGProof",
        "KRYPTO.blake2b256",
        "KRYPTO.blake2b256raw",
        "KRYPTO.ed25519verify",
        "KRYPTO.p256verify",
        "KRYPTO.bls12G1Add",
        "KRYPTO.bls12G1InSubgroup",
        "KRYPTO.bls12G1Msm",
        "KRYPTO.bls12G1Mul",
        "KRYPTO.bls12G1OnCurve",
        "KRYPTO.bls12G2Add",
        "KRYPTO.bls12G2InSubgroup",
        "KRYPTO.bls12G2Msm",
        "KRYPTO.bls12G2Mul",
        "KRYPTO.bls12G2OnCurve",
        "KRYPTO.bls12MapFp2ToG2",
        "KRYPTO.bls12MapFpToG1",
        "KRYPTO.bls12PairingCheck",
    ];

    /// The table is the source of truth outside the host namespaces, and only its entries are:
    /// a table serving a new namespace makes the names its entries give read as evaluated and no
    /// other name of that namespace, an empty one makes the crypto names read as not evaluated,
    /// whatever namespace constant the backend keeps for them.
    #[test]
    fn a_name_outside_the_host_namespaces_is_evaluated_as_an_entry_of_its_table_serves_it() {
        let toy = toy_table();
        let empty = new_table();
        assert!(evaluates_with(&toy, "TOY.zero"));
        assert!(toy.serves_namespace_of("TOY.other"));
        assert!(!evaluates_with(&toy, "TOY.other"));
        assert!(!evaluates_with(&empty, "TOY.zero"));
        assert!(!evaluates_with(&toy, "OTHER.zero"));
        assert!(!evaluates_with(&toy, "nonamespace"));
        for hook in SERVED_CRYPTO.into_iter().chain(UNSERVED_CRYPTO) {
            assert!(!evaluates_with(&empty, hook), "{hook}");
            assert!(!evaluates_with(&toy, hook), "{hook}");
        }
    }

    /// A host namespace's hook is the backend's dispatch's, read the same under every table.
    #[test]
    fn a_host_hook_reads_the_same_under_every_table() {
        for table in [toy_table(), new_table()] {
            assert!(evaluates_with(&table, "INT.add"));
            assert!(evaluates_with(&table, "KEQUAL.ite"));
            assert!(!evaluates_with(&table, "FLOAT.acos"));
            for hook in NOT_EVALUATED {
                assert!(!evaluates_with(&table, hook), "{hook}");
            }
        }
    }

    /// A definition reads the table it is loaded with.
    #[test]
    fn a_definition_reads_the_table_it_is_loaded_with() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-symbol Lblzero{}() : SortInt{} [function{}(), hook{}("TOY.zero")]
            endmodule []"#,
        )
        .expect("the fixture parses");
        let toy = BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", toy_table())
            .expect("the fixture loads with the toy table");
        let empty = BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", new_table())
            .expect("the fixture loads with an empty table");
        assert!(toy.evaluates_hook("TOY.zero"));
        assert!(!toy.evaluates_hook("TOY.other"));
        assert!(!empty.evaluates_hook("TOY.zero"));
        for definition in [&toy, &empty] {
            assert!(definition.evaluates_hook("INT.add"));
            for hook in SERVED_CRYPTO.into_iter().chain(UNSERVED_CRYPTO) {
                assert!(!definition.evaluates_hook(hook), "{hook}");
            }
        }
    }

    /// With the default table a name reads as evaluated exactly when an entry serves it, and
    /// that agrees with the dispatch: every name it serves, aliases included, is evaluated and
    /// dispatched; a name of a namespace it serves that no entry gives (`KRYPTO.sha512`) is
    /// neither, the evaluation route answering `NotImplemented` for it whatever its arguments.
    #[cfg(feature = "krypto")]
    #[test]
    fn a_name_the_default_table_serves_is_evaluated_and_no_other_name_of_its_namespaces_is() {
        let table = crate::hook_table::default_table();
        for hook in crate::hook_table::default_table_names() {
            assert!(evaluates(hook), "{hook}");
            assert!(dispatched(hook), "{hook}");
        }
        for hook in SERVED_CRYPTO {
            assert!(evaluates(hook), "{hook}");
        }
        for hook in UNSERVED_CRYPTO {
            assert!(table.serves_namespace_of(hook), "{hook}");
            assert!(table.lookup(hook).is_none(), "{hook}");
            assert!(!evaluates(hook), "{hook}");
            assert!(!dispatched(hook), "{hook}");
        }
        assert!(!evaluates("TOY.zero"));
    }

    /// Without `krypto` the default table is empty and serves no crypto name.
    #[cfg(not(feature = "krypto"))]
    #[test]
    fn without_krypto_the_default_table_evaluates_no_crypto_name() {
        for hook in SERVED_CRYPTO.into_iter().chain(UNSERVED_CRYPTO) {
            assert!(!evaluates(hook), "{hook}");
        }
    }
}
