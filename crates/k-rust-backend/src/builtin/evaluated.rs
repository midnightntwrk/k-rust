//! Which hooks the evaluator applies: [`evaluates`]; a responsibility, not an algorithm; no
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
//! loaded with (`crate::hook_table`), so which of those the evaluator applies is read from that
//! table, not from a list of namespaces kept here: the definition's own table where a definition
//! is at hand ([`BackendDefinition::evaluates_hook`]), the default table where none is
//! ([`evaluates`]).

use k_rust_hooks::HookTable;

use crate::{definition::BackendDefinition, hook_table::HOST_NAMESPACES, term::names::HookName};

/// The hooks of the backend's own namespaces that the dispatch answers `NotImplemented` by name: no
/// builtin step exists at them. Each is checked against the dispatch
/// (`every_hook_of_the_builtin_modules_agrees_with_the_dispatch`).
const NOT_EVALUATED: &[&str] = &[
    "BYTES.bytes2hex",
    "BYTES.getMInt",
    "BYTES.lengthMInt",
    "BYTES.memset",
    "BYTES.padLeftMInt",
    "BYTES.padRightMInt",
    "BYTES.replaceAtMInt",
    "BYTES.substrMInt",
    "BYTES.updateMInt",
    "FLOAT.acos",
    "FLOAT.asin",
    "FLOAT.atan",
    "FLOAT.atan2",
    "FLOAT.cos",
    "FLOAT.exp",
    "FLOAT.exponent",
    "FLOAT.log",
    "FLOAT.minValue",
    "FLOAT.pow",
    "FLOAT.rat2float",
    "FLOAT.rem",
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
    "LIST.getMInt",
    "LIST.push",
    "LIST.sizeMInt",
    "LIST.updateMInt",
    "MINT.MInt2bytes",
    "MINT.bytes2MInt",
    "MINT.literal",
    "MINT.pow",
    "MINT.round",
    "MINT.sext",
    "MINT.smax",
    "MINT.smin",
    "MINT.umax",
    "MINT.umin",
    "STRING.category",
    "STRING.directionality",
    "STRING.findChar",
    "STRING.float2string",
    "STRING.floatFormat",
    "STRING.replace",
    "STRING.replaceFirst",
    "STRING.rfindChar",
    "STRING.string2float",
    "STRING.uuid",
    "SUBSTITUTION.substMany",
];

/// Whether the evaluator takes a step at some application of `hook` in a definition loaded with
/// `table`. A hook of one of the backend's own namespaces ([`HOST_NAMESPACES`]) is the backend's
/// dispatch's, which a table never serves: it takes a step unless the dispatch answers
/// `NotImplemented` for its name. Any other hook takes a step only through `table`: it reads as
/// evaluated when `table` serves its namespace. A hook without a namespace takes no step.
///
/// Answering `true` for a hook that takes no step only costs precision (its equations are paired
/// with a written meaning, or reported for lacking one); answering `false` for a hook that takes
/// a step would leave its equations unchecked against it. So a hook of an evaluated namespace is
/// read as evaluated unless the dispatch is known to answer `NotImplemented` for its name; a
/// name of a served namespace that no entry gives is still read as evaluated here.
#[must_use]
pub(crate) fn evaluates_with(table: &HookTable, hook: &str) -> bool {
    let Some(name) = HookName::parse(hook) else {
        return false;
    };
    if HOST_NAMESPACES.contains(&name.namespace) {
        !NOT_EVALUATED.contains(&hook)
    } else {
        table.serves_namespace(name.namespace)
    }
}

/// [`evaluates_with`] the default table (`crate::hook_table::default_table`): for a reader with
/// no definition at hand, or whose definition is loaded with the default table.
#[must_use]
pub(crate) fn evaluates(hook: &str) -> bool {
    evaluates_with(crate::hook_table::context_free().table(), hook)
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

    use super::{NOT_EVALUATED, evaluates, evaluates_with};
    use crate::{
        builtin::{BuiltinResult, UnsupportedHookReason, evaluate_hook},
        definition::BackendDefinition,
        hook_table::new_table,
        term::{Sort, Term, Variable},
    };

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

    /// Whether the dispatch, outside an execution, answers anything but `NotImplemented` for an
    /// application of `hook` to fresh variables of some arity up to five: an implemented hook
    /// reads its arguments (answering `NotApplicable` or an arity error), an unimplemented one is
    /// refused by name whatever its arguments.
    fn dispatched(hook: &str) -> bool {
        (0..=5).any(|arity| {
            let arguments = (0..arity)
                .map(|index| {
                    Term::variable(Variable::new(format!("X{index}"), Sort::simple("SortInt")))
                })
                .collect::<Vec<_>>();
            let answer = std::panic::catch_unwind(|| evaluate_hook(hook, &arguments));
            !matches!(
                answer,
                Ok(Ok(Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::NotImplemented
                ))))
            )
        })
    }

    /// The console hooks evaluated only inside an execution, which has the console: outside one
    /// the dispatch declines them as `NotImplemented` (`execution_context`).
    const IN_EXECUTION: [&str; 4] = ["IO.getc", "IO.read", "IO.putc", "IO.write"];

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

    /// The names the default table serves when built with the feature `krypto`, beside names
    /// of no table's namespace.
    const CRYPTO: [&str; 4] = [
        "KRYPTO.sha256",
        "HASH.keccak256",
        "SECP256K1.ecdsaRecover",
        "KRYPTO.sha512",
    ];

    /// The table is the source of truth outside the host namespaces: a table serving a new
    /// namespace makes its names read as evaluated, an empty one makes the crypto names read as
    /// not evaluated, whatever namespace constant the backend keeps for them.
    #[test]
    fn a_name_outside_the_host_namespaces_is_evaluated_as_its_table_serves_it() {
        let toy = toy_table();
        let empty = new_table();
        assert!(evaluates_with(&toy, "TOY.zero"));
        // A name of a served namespace that no entry gives still reads as evaluated (HM-16).
        assert!(evaluates_with(&toy, "TOY.other"));
        assert!(!evaluates_with(&empty, "TOY.zero"));
        assert!(!evaluates_with(&toy, "OTHER.zero"));
        assert!(!evaluates_with(&toy, "nonamespace"));
        for hook in CRYPTO {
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
            assert!(!evaluates_with(&table, "BYTES.bytes2hex"));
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
        assert!(!empty.evaluates_hook("TOY.zero"));
        for definition in [&toy, &empty] {
            assert!(definition.evaluates_hook("INT.add"));
            for hook in CRYPTO {
                assert!(!definition.evaluates_hook(hook), "{hook}");
            }
        }
    }

    /// Behaviour preserved with the default table: every name of a namespace it serves reads as
    /// evaluated, `KRYPTO.sha512`, which no entry gives, included (HM-16 corrects that).
    #[cfg(feature = "krypto")]
    #[test]
    fn every_name_of_a_namespace_the_default_table_serves_reads_as_evaluated() {
        for hook in crate::hook_table::default_table_names() {
            assert!(evaluates(hook), "{hook}");
        }
        for hook in CRYPTO {
            assert!(evaluates(hook), "{hook}");
        }
        assert!(!evaluates("TOY.zero"));
    }

    /// Without `krypto` the default table is empty and serves no crypto name.
    #[cfg(not(feature = "krypto"))]
    #[test]
    fn without_krypto_the_default_table_evaluates_no_crypto_name() {
        for hook in CRYPTO {
            assert!(!evaluates(hook), "{hook}");
        }
    }
}
