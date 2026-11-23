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
//! Under the test-only feature `krypto-module` the table serves the same hooks from `KRYPTO`'s
//! hook module through the wasmtime provider instead ([`module`]).
//!
//! This module names `KRYPTO` because it is where the default table's provider is chosen; the
//! rest of the backend outside tests reads a served hook only through the table's entries.
//!
//! [`BackendDefinition::internalize`]: crate::definition::BackendDefinition::internalize

use k_rust_hooks::HookTable;

/// The default table, its providers registered in a table that reserves the host namespaces
/// ([`crate::hook_table::new_table`]).
#[cfg(all(feature = "krypto", not(feature = "krypto-module")))]
pub(crate) fn default_table() -> HookTable {
    let mut table = crate::hook_table::new_table();
    table
        .register(std::sync::Arc::new(k_rust_hooks_krypto::provider()))
        .expect("KRYPTO's provider serves no host namespace and is the table's only provider");
    table
}

/// The default table with `KRYPTO` served by its hook module ([`module`]).
#[cfg(feature = "krypto-module")]
pub(crate) fn default_table() -> HookTable {
    let mut table = crate::hook_table::new_table();
    table
        .register(module::provider())
        .expect("KRYPTO's module serves no host namespace and is the table's only provider");
    table
}

/// The default table without `KRYPTO`'s provider: empty.
#[cfg(not(feature = "krypto"))]
pub(crate) fn default_table() -> HookTable {
    crate::hook_table::new_table()
}

/// `KRYPTO` served from its hook module (`crates/k-rust-hooks-krypto-module`) through
/// `k-rust-hook-wasmtime`, under the test-only feature `krypto-module` (HM-22b): the parity
/// check runs the HM-10 test set with this table and expects the native provider's results.
///
/// The module is the stripped module that crate's `tests/module/check.sh` writes
/// (`$CARGO_TARGET_DIR/krypto-module/krypto.stripped.wasm`), named at build time by the
/// environment variable `K_RUST_KRYPTO_MODULE`, an absolute path; a build with the feature and
/// without the variable fails. No shipped crate enables the feature, and k-rust's build identity
/// does not cover the module's bytes or the wasmtime crates. The feature is for native targets
/// only (wasmtime does not run on wasm32).
///
/// # What parity excludes
///
/// The native provider polls the run ([`StopPoll::check`](k_rust_hooks::StopPoll::check)) per
/// 64 KiB chunk of a hashed input and per element of a pairing; the module is polled once per
/// call, before it runs. So a result that counts or is bounded by polls may differ, and is not
/// part of parity: a run under a bound of polls (`maxPolls`, its `poll-bound` halt), a reported
/// count of polls (`polls`), any work under a poll budget whose stop falls in or after a crypto
/// application (`stop::with_poll_budget`, the confluence check's condition budget included), and
/// any stop (a cancellation, a deadline) raised while a call runs, which the native provider
/// meets mid-call and the module only at its next call.
///
/// The module runs under [`Limits::default`] with a larger fuel budget ([`FUEL`]), and on a
/// native stack segment that holds the engine's stack limit ([`OnItsStack`]); a
/// [`StopCause::HookExhausted`](crate::stop::StopCause::HookExhausted) in a parity run is a limit
/// of the module's runtime, not a divergence of `KRYPTO`'s meaning.
#[cfg(feature = "krypto-module")]
mod module {
    use std::sync::Arc;

    use k_rust_hook_wasmtime::{Limits, WasmProvider};
    use k_rust_hooks::{EntryIndex, HookProvider, Manifest, Outcome, Reading, StopPoll, Stopped};

    #[cfg(target_family = "wasm")]
    compile_error!(
        "the feature `krypto-module` runs KRYPTO's module under wasmtime, which needs a native target"
    );

    /// The module's bytes, read at build time.
    static MODULE: &[u8] = include_bytes!(env!(
        "K_RUST_KRYPTO_MODULE",
        "the feature `krypto-module` needs K_RUST_KRYPTO_MODULE, the absolute path of KRYPTO's \
         stripped hook module: run crates/k-rust-hooks-krypto-module/tests/module/check.sh, which \
         writes $CARGO_TARGET_DIR/krypto-module/krypto.stripped.wasm"
    ));

    /// The fuel of one call: ten times the provider's default (about ten seconds of compiled
    /// code), so that a call the native provider answers is not stopped by the budget.
    const FUEL: u64 = 10_000_000_000;

    /// The native stack the host's side of a call takes beyond the engine's stack limit
    /// (instantiation, the entry trampolines, the reading and decoding of the outcome).
    const HOST_STACK: usize = 256 << 10;

    /// The provider on a stack that holds a call: the wasmtime provider needs
    /// `max_wasm_stack_bytes` of native stack beyond its own use, while the simplifier keeps only
    /// `stop::STACK_RED_ZONE` free where it applies a hook, so a call with less left runs on a
    /// new segment.
    struct OnItsStack(WasmProvider);

    impl HookProvider for OnItsStack {
        fn manifest(&self) -> &Manifest {
            self.0.manifest()
        }

        fn evaluate(
            &self,
            entry: EntryIndex,
            readings: &[Reading],
            poll: &mut dyn StopPoll,
        ) -> Result<Outcome, Stopped> {
            let needed = self.0.limits().max_wasm_stack_bytes + HOST_STACK;
            stacker::maybe_grow(needed, 2 * needed, || {
                self.0.evaluate(entry, readings, poll)
            })
        }
    }

    /// The module loaded, refused loudly: a module that does not load is a broken build of the
    /// test set, not a run without `KRYPTO`.
    pub(super) fn provider() -> Arc<dyn HookProvider> {
        let limits = Limits {
            fuel: FUEL,
            ..Limits::default()
        };
        let provider = WasmProvider::load(MODULE, limits, std::iter::empty::<&str>())
            .unwrap_or_else(|error| {
                panic!("KRYPTO's hook module (K_RUST_KRYPTO_MODULE) does not load: {error}")
            });
        Arc::new(OnItsStack(provider))
    }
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

/// The cost of one `KRYPTO.keccak256` call through each provider (HM-22c): the native provider
/// (`k_rust_hooks_krypto::provider()` in a table built as [`default_table`] builds it without
/// the feature) and `KRYPTO`'s hook module as the feature's [`default_table`] serves it
/// ([`module::provider`]: a fresh wasmtime instance per call, on its own stack segment when the
/// current one is short). Both are timed twice: the provider's own evaluation of the entry
/// ([`k_rust_hooks::Served::evaluate`] on a read argument) and the backend's whole application
/// of the hook (`hook_table::evaluate` on a `Bytes` term: reading, the host's poll, the provider,
/// the result term), the route a rewrite takes. The two routes must give the same results, and
/// the provider's digest must be the `sha3` crate's Keccak-256 of the input.
///
/// A timing, so ignored; run it in a release build (`KRYPTO_BENCH_CALLS` calls per route and
/// size, default 20,000):
///
/// ```sh
/// K_RUST_KRYPTO_MODULE=$CARGO_TARGET_DIR/krypto-module/krypto.stripped.wasm \
///   with-z3-static-5.3.3 cargo test --release -p k-rust-backend --no-default-features \
///   --features krypto-module --lib -- --ignored --nocapture default_hooks::per_call
/// ```
#[cfg(all(test, feature = "krypto-module"))]
mod per_call {
    use std::{hint::black_box, sync::Arc, time::Instant};

    use k_rust_hooks::{HookTable, NeverStop, Outcome, Reading, Value};
    use sha3::{Digest, Keccak256};

    use crate::{
        builtin::BuiltinResult,
        hook_table::{self, HookHost, new_table},
        term::Term,
    };

    const HOOK: &str = "KRYPTO.keccak256";

    fn native_table() -> HookTable {
        let mut table = new_table();
        table
            .register(Arc::new(k_rust_hooks_krypto::provider()))
            .expect("KRYPTO's provider serves no host namespace and is the table's only provider");
        table
    }

    fn calls() -> u32 {
        std::env::var("KRYPTO_BENCH_CALLS").map_or(20_000, |calls| {
            calls
                .parse()
                .expect("KRYPTO_BENCH_CALLS is a positive number of calls")
        })
    }

    /// The mean wall time of `call` in nanoseconds over `calls` calls, after one call outside the
    /// timing (the first call of a route may fill caches the others then find).
    fn nanoseconds_per_call<T>(calls: u32, mut call: impl FnMut() -> T) -> f64 {
        black_box(call());
        let start = Instant::now();
        for _ in 0..calls {
            black_box(call());
        }
        start.elapsed().as_nanos() as f64 / f64::from(calls)
    }

    /// The backend's application of `HOOK` to `argument` with `host`'s table.
    fn apply(host: &HookHost, argument: &Term) -> BuiltinResult {
        hook_table::evaluate(host, HOOK, std::slice::from_ref(argument), &mut None)
            .expect("the table serves KRYPTO.keccak256")
            .expect("no stop and no hook failure")
    }

    #[test]
    #[ignore = "a timing: run it in a release build with --ignored --nocapture (HM-22c)"]
    fn keccak256_costs_per_call_natively_and_from_the_module() {
        assert!(
            cfg!(not(debug_assertions)),
            "time a release build (--release)"
        );
        let calls = calls();
        let routes = [
            ("native", native_table()),
            ("module", super::default_table()),
        ];
        for size in [32_usize, 1024] {
            let input: Vec<u8> = (0..size).map(|i| (i * 31 + 7) as u8).collect();
            let expected: String = Keccak256::digest(&input)
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect();
            let readings = [Reading::Value(Value::Bytes(input.clone()))];
            let argument = Term::bytes(input);
            let mut results = Vec::new();
            let mut costs = Vec::new();
            for (route, table) in &routes {
                let served = table
                    .lookup(HOOK)
                    .expect("the table serves KRYPTO.keccak256");
                let evaluate = || served.evaluate(&readings, &mut NeverStop).expect("no stop");
                assert_eq!(
                    evaluate(),
                    Outcome::Value(Value::String(expected.clone())),
                    "the {route} provider's KRYPTO.keccak256 of {size} bytes"
                );
                let host = HookHost::unresolved(table.clone());
                results.push(apply(&host, &argument));
                let provider = nanoseconds_per_call(calls, evaluate);
                let applied = nanoseconds_per_call(calls, || apply(&host, &argument));
                println!(
                    "{HOOK} of {size:>4} bytes, {route}: {applied:>10.0} ns/call applied, \
                     {provider:>10.0} ns/call in the provider ({calls} calls)"
                );
                costs.push(applied);
            }
            assert_eq!(
                results[0], results[1],
                "the native and module applications of {HOOK} to {size} bytes"
            );
            println!(
                "{HOOK} of {size:>4} bytes: module - native {:.0} ns/call, module / native {:.1}",
                costs[1] - costs[0],
                costs[1] / costs[0]
            );
        }
    }
}
