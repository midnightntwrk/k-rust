use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::Instant;

use k_rust_hook_validate::{Identity, NamespaceCollision, Refusal};
use k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks::{
    BuiltinSort, Entry, EntryIndex, Exhausted, HookProvider, HookTable, Kind, Manifest,
    ManifestError, NeverStop, Outcome, Reading, RequirementIndex, StopPoll, Stopped, Undefinedness,
    Value,
};
use k_rust_hooks_abi::{encode_manifest, encode_outcome};

use crate::{HookEngine, Limits, LoadError, WasmProvider};

const INT: Kind = Kind::Sort(BuiltinSort::Int);

/// A poll that records what the provider did with it.
#[derive(Default)]
struct Recording {
    stop: bool,
    checks: usize,
    exhausted: Vec<Exhausted>,
}

impl StopPoll for Recording {
    fn check(&mut self) -> Result<(), Stopped> {
        self.checks += 1;
        if self.stop {
            Err(Stopped::raised())
        } else {
            Ok(())
        }
    }

    fn exhausted(&mut self, resource: Exhausted) -> Stopped {
        self.exhausted.push(resource);
        Stopped::raised()
    }
}

/// Small limits, so that the stop tests stop quickly: 16 pages of memory.
const LIMITS: Limits = Limits {
    fuel: 10_000_000,
    memory_cap_bytes: 16 * 65_536,
    table_elements_cap: 1_000,
    max_wasm_stack_bytes: 512 << 10,
};

/// The manifest of the hand-written modules: `T.f(Int) -> Int`.
fn manifest_in(namespace: &str) -> Manifest {
    Manifest {
        provider: "test".into(),
        namespaces: vec![namespace.into()],
        entries: vec![Entry::new(format!("{namespace}.f"), vec![INT], INT)],
    }
}

fn int(value: i64) -> Value {
    Value::Int(BigInt::from(value))
}

/// `bytes` as a WAT data string.
fn data(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut text, byte| {
        write!(text, "\\{byte:02x}").unwrap();
        text
    })
}

/// Where the hand-written modules keep the outcome bytes they return.
const OUTCOME_AT: u32 = 2048;

/// A hand-written hook module: `manifest` returns the encoding of `manifest` (at address 0),
/// `alloc` bumps global 0 from 4096, `dealloc` does nothing, and `evaluate` runs `evaluate`
/// (whose locals 0 and 1 are the request's address and length), with the bytes `outcome` at
/// [`OUTCOME_AT`]. `extra` adds items (functions from index 4, global 1 onwards).
///
/// No item is named (`$x`): `wat` would write a `name` section, a custom section the validator
/// refuses.
fn module_with(
    memory: &str,
    manifest: &[u8],
    outcome: &[u8],
    evaluate: &str,
    extra: &str,
) -> Vec<u8> {
    assert!(manifest.len() < OUTCOME_AT as usize);
    let manifest_span = (manifest.len() as u64) << 32;
    let text = format!(
        r#"(module
  {memory}
  (global (mut i32) (i32.const 4096))
  (data (i32.const 0) "{manifest_data}")
  (data (i32.const {OUTCOME_AT}) "{outcome_data}")
  (func (export "alloc") (param i32) (result i32)
    global.get 0
    global.get 0
    local.get 0
    i32.add
    global.set 0)
  (func (export "dealloc") (param i32 i32))
  (func (export "manifest") (result i64) i64.const {manifest_span})
  (func (export "evaluate") (param i32 i32) (result i64) {evaluate})
  {extra})"#,
        manifest_data = data(manifest),
        outcome_data = data(outcome),
    );
    wat::parse_str(text).expect("valid WAT")
}

/// The `i64.const` of the span of the outcome bytes.
fn outcome_span(outcome: &[u8]) -> String {
    format!(
        "i64.const {}",
        (outcome.len() as u64) << 32 | u64::from(OUTCOME_AT)
    )
}

/// A module serving [`manifest_in`]`("T")` whose `evaluate` runs `evaluate` after `outcome` is
/// placed in memory.
fn module(outcome: &[u8], evaluate: &str, extra: &str) -> Vec<u8> {
    module_with(
        r#"(memory (export "memory") 1)"#,
        &encode_manifest(&manifest_in("T")).unwrap(),
        outcome,
        evaluate,
        extra,
    )
}

/// A module whose `evaluate` returns `outcome`'s encoding.
fn returning(outcome: &Outcome) -> Vec<u8> {
    let outcome = encode_outcome(outcome).unwrap();
    module(&outcome, &outcome_span(&outcome), "")
}

fn load(bytes: &[u8]) -> WasmProvider {
    WasmProvider::load(bytes, LIMITS, Vec::<String>::new()).expect("the module loads")
}

fn load_error(bytes: &[u8]) -> LoadError {
    WasmProvider::load(bytes, LIMITS, Vec::<String>::new()).expect_err("a refused module")
}

/// `T.f(7)` with a recording poll: the result and the poll.
fn call(provider: &WasmProvider) -> (Result<Outcome, Stopped>, Recording) {
    let mut poll = Recording::default();
    let result = provider.evaluate(EntryIndex(0), &[Reading::Value(int(7))], &mut poll);
    (result, poll)
}

/// The outcome of `T.f(7)`, which must poll once and not stop.
fn outcome(provider: &WasmProvider) -> Outcome {
    let (result, poll) = call(provider);
    assert_eq!(poll.checks, 1, "one poll per call");
    assert!(poll.exhausted.is_empty(), "no stop: {:?}", poll.exhausted);
    result.expect("an outcome, not a stop")
}

/// The failure message of `T.f(7)`, which must name the module.
fn failure(provider: &WasmProvider) -> String {
    match outcome(provider) {
        Outcome::Failed(message) => {
            assert!(
                message.starts_with(&format!("hook module test ({}): ", provider.identity())),
                "{message}"
            );
            message
        }
        other => panic!("expected Failed, got {other:?}"),
    }
}

/// The resource whose exhaustion stopped `T.f(7)`.
fn stop(provider: &WasmProvider) -> Exhausted {
    let (result, poll) = call(provider);
    assert_eq!(poll.checks, 1, "one poll per call");
    assert!(result.is_err(), "expected a stop, got {result:?}");
    match poll.exhausted.as_slice() {
        [resource] => *resource,
        other => panic!("expected one exhausted resource, got {other:?}"),
    }
}

#[test]
fn the_provider_is_send_and_sync() {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<WasmProvider>();
    assert_send_sync::<HookEngine>();
}

#[test]
fn an_accepted_module_serves_its_manifest_identity_and_outcome() {
    let bytes = returning(&Outcome::Value(int(42)));
    let provider = load(&bytes);
    assert_eq!(provider.manifest(), &manifest_in("T"));
    assert_eq!(provider.identity(), Identity::of(&bytes));
    assert_eq!(outcome(&provider), Outcome::Value(int(42)));
    // It registers in a hook table like any provider.
    let mut table = HookTable::default();
    table
        .register(std::sync::Arc::new(provider))
        .expect("no collision");
}

#[test]
fn a_stopping_poll_stops_before_the_module_runs() {
    // The module would trap if it ran; the stop comes first and nothing is exhausted.
    let provider = load(&module(&[], "unreachable", ""));
    let mut poll = Recording {
        stop: true,
        ..Recording::default()
    };
    let result = provider.evaluate(EntryIndex(0), &[Reading::Value(int(7))], &mut poll);
    assert!(result.is_err());
    assert_eq!((poll.checks, poll.exhausted.as_slice()), (1, &[][..]));
}

#[test]
fn a_trap_is_failed_naming_the_module() {
    let message = failure(&load(&module(&[], "unreachable", "")));
    assert!(
        message.ends_with("evaluate trapped: wasm trap: wasm `unreachable` instruction executed"),
        "{message}"
    );
    let message = failure(&load(&module(
        &[],
        "i32.const 1 i32.const 0 i32.div_u drop i64.const 0",
        "",
    )));
    assert!(message.contains("integer divide by zero"), "{message}");
}

#[test]
fn a_trap_in_alloc_is_failed() {
    let manifest = encode_manifest(&manifest_in("T")).unwrap();
    let text = format!(
        r#"(module (memory (export "memory") 1)
  (data (i32.const 0) "{}")
  (func (export "alloc") (param i32) (result i32) unreachable)
  (func (export "dealloc") (param i32 i32))
  (func (export "manifest") (result i64) i64.const {})
  (func (export "evaluate") (param i32 i32) (result i64) i64.const 0))"#,
        data(&manifest),
        (manifest.len() as u64) << 32
    );
    let message = failure(&load(&wat::parse_str(text).unwrap()));
    assert!(message.contains("alloc trapped"), "{message}");
}

#[test]
fn an_infinite_loop_is_a_fuel_stop() {
    let provider = load(&module(&[], "loop br 0 end unreachable", ""));
    assert_eq!(stop(&provider), Exhausted::Fuel);
}

#[test]
fn deep_recursion_is_a_stack_stop() {
    // Function 4 calls itself forever; the fuel would last far longer than the stack.
    let provider = load(&module(&[], "call 4 unreachable", "(func call 4)"));
    assert_eq!(stop(&provider), Exhausted::Stack);
}

#[test]
fn a_growth_past_the_cap_is_a_memory_stop_whatever_the_module_does_next() {
    let ok = encode_outcome(&Outcome::Value(int(1))).unwrap();
    // The cap is 16 pages; the module asks for 100 more, then traps on the failure.
    let traps = module(
        &ok,
        "i32.const 100 memory.grow i32.const -1 i32.eq if unreachable end i64.const 0",
        "",
    );
    assert_eq!(stop(&load(&traps)), Exhausted::Memory);
    // It asks, ignores the failure and returns a valid outcome: still a stop.
    let recovers = module(
        &ok,
        &format!("i32.const 100 memory.grow drop {}", outcome_span(&ok)),
        "",
    );
    assert_eq!(stop(&load(&recovers)), Exhausted::Memory);
    // It asks, then loops: memory comes first.
    let loops = module(
        &ok,
        "i32.const 100 memory.grow drop loop br 0 end unreachable",
        "",
    );
    assert_eq!(stop(&load(&loops)), Exhausted::Memory);
}

#[test]
fn a_growth_under_the_cap_is_no_stop() {
    let ok = encode_outcome(&Outcome::Value(int(1))).unwrap();
    // 1 + 15 pages is the cap exactly.
    let grows = module(
        &ok,
        &format!(
            "i32.const 15 memory.grow i32.const -1 i32.eq if unreachable end {}",
            outcome_span(&ok)
        ),
        "",
    );
    assert_eq!(outcome(&load(&grows)), Outcome::Value(int(1)));
}

#[test]
fn a_growth_past_the_declared_maximum_is_the_modules_own_behaviour() {
    // The module declares at most 2 pages, under the cap of 16: growing by 4 fails on every
    // host, and the module returns its outcome as on any host.
    let ok = encode_outcome(&Outcome::Value(int(1))).unwrap();
    let bytes = module_with(
        r#"(memory (export "memory") 1 2)"#,
        &encode_manifest(&manifest_in("T")).unwrap(),
        &ok,
        &format!(
            "i32.const 4 memory.grow i32.const -1 i32.ne if unreachable end {}",
            outcome_span(&ok)
        ),
        "",
    );
    assert_eq!(outcome(&load(&bytes)), Outcome::Value(int(1)));
}

#[test]
fn a_table_growth_past_the_cap_is_a_memory_stop() {
    let ok = encode_outcome(&Outcome::Value(int(1))).unwrap();
    let bytes = module(
        &ok,
        &format!(
            "ref.null func i32.const 5000 table.grow 0 drop {}",
            outcome_span(&ok)
        ),
        "(table 1 funcref)",
    );
    assert_eq!(stop(&load(&bytes)), Exhausted::Memory);
}

#[test]
fn malformed_outcome_bytes_are_failed() {
    let message = failure(&load(&module(&[0xff], &outcome_span(&[0xff]), "")));
    assert!(message.contains("the outcome does not decode"), "{message}");
    // A valid outcome followed by a stray byte is not exactly an encoding.
    let mut trailing = encode_outcome(&Outcome::Value(int(1))).unwrap();
    trailing.push(0);
    let message = failure(&load(&module(&trailing, &outcome_span(&trailing), "")));
    assert!(message.contains("the outcome does not decode"), "{message}");
}

#[test]
fn an_outcome_its_entry_does_not_admit_is_failed() {
    let message = failure(&load(&returning(&Outcome::Value(Value::Bool(true)))));
    assert!(message.contains("not one its entry admits"), "{message}");
    // Undescribed `\bottom` is of class outside-domain, which `T.f` does not list.
    let undescribed = Outcome::Undefined(Undefinedness::Undescribed {
        alternatives: vec![k_rust_hooks::Alternative::Argument(0)],
    });
    let message = failure(&load(&returning(&undescribed)));
    assert!(
        message.contains("the undeclared chosen class OutsideDomain"),
        "{message}"
    );
}

#[test]
fn a_span_or_alloc_address_outside_memory_is_failed() {
    let message = failure(&load(&module(&[], "i64.const 0x0000006400010000", "")));
    assert!(message.contains("outside memory"), "{message}");
    // An address just past the end with a length of 1, and the i32 address read unsigned.
    let message = failure(&load(&module(&[], "i64.const 0x00000001ffffffff", "")));
    assert!(message.contains("outside memory"), "{message}");

    let manifest = encode_manifest(&manifest_in("T")).unwrap();
    let text = format!(
        r#"(module (memory (export "memory") 1)
  (data (i32.const 0) "{}")
  (func (export "alloc") (param i32) (result i32) i32.const 65535)
  (func (export "dealloc") (param i32 i32))
  (func (export "manifest") (result i64) i64.const {})
  (func (export "evaluate") (param i32 i32) (result i64) i64.const 0))"#,
        data(&manifest),
        (manifest.len() as u64) << 32
    );
    let message = failure(&load(&wat::parse_str(text).unwrap()));
    assert!(message.contains("alloc("), "{message}");
}

#[test]
fn the_request_is_written_where_alloc_says() {
    // `evaluate` checks that it got the encoding of `T.f(7)` at address 4096, the bump
    // allocator's first buffer: entry 0, one reading, a Value reading of Int(7).
    let request =
        k_rust_hooks_abi::encode_request(EntryIndex(0), &[Reading::Value(int(7))]).unwrap();
    let ok = encode_outcome(&Outcome::Value(int(1))).unwrap();
    let mut checks = String::new();
    for (offset, byte) in request.iter().enumerate() {
        write!(
            checks,
            "i32.const {} i32.load8_u i32.const {byte} i32.ne if unreachable end ",
            4096 + offset
        )
        .unwrap();
    }
    let body = format!(
        "local.get 0 i32.const 4096 i32.ne if unreachable end \
         local.get 1 i32.const {} i32.ne if unreachable end {checks} {}",
        request.len(),
        outcome_span(&ok)
    );
    assert_eq!(
        outcome(&load(&module(&ok, &body, ""))),
        Outcome::Value(int(1))
    );
}

#[test]
fn no_state_carries_over_between_calls() {
    // The outcome is Int(n); the module increments global 1 and stores it as n, so a reused
    // instance would answer 1, 2, 3, ….
    let one = encode_outcome(&Outcome::Value(int(1))).unwrap();
    // Outcome::Value, Value::Int, a length of 1, the byte 1.
    assert_eq!(one, [0, 0, 1, 0, 0, 0, 1]);
    let value_at = OUTCOME_AT + 6;
    let counter = format!(
        "global.get 1 i32.const 1 i32.add global.set 1 \
         i32.const {value_at} global.get 1 i32.store8 {}",
        outcome_span(&one)
    );
    let zero = encode_outcome(&Outcome::Value(int(0))).unwrap();
    let mut zeroed = one.clone();
    zeroed[6] = 0;
    // Int 0 with a one-byte payload is not the shortest form, so the data starts undecodable and
    // only the call's store makes it Int(1).
    assert_ne!(zeroed, zero);
    let provider = load(&module(
        &zeroed,
        &counter,
        "(global (mut i32) (i32.const 0))",
    ));
    // The module's memory too: it adds 1 to the byte it returns.
    let bump = format!(
        "i32.const {value_at} i32.const {value_at} i32.load8_u i32.const 1 i32.add i32.store8 {}",
        outcome_span(&one)
    );
    let memory = load(&module(&zeroed, &bump, ""));
    for _ in 0..3 {
        assert_eq!(outcome(&provider), Outcome::Value(int(1)));
        assert_eq!(outcome(&memory), Outcome::Value(int(1)));
    }
}

#[test]
fn a_namespace_collision_refuses_the_module() {
    let bytes = returning(&Outcome::Value(int(1)));
    let error = WasmProvider::load(&bytes, LIMITS, ["X", "T"]).expect_err("T is loaded");
    assert!(
        matches!(&error, LoadError::Namespace(NamespaceCollision::Loaded { namespace }) if namespace == "T"),
        "{error}"
    );
    WasmProvider::load(&bytes, LIMITS, ["X"]).expect("no collision");

    let reserved = module_with(
        r#"(memory (export "memory") 1)"#,
        &encode_manifest(&manifest_in("INT")).unwrap(),
        &[],
        "i64.const 0",
        "",
    );
    let error = load_error(&reserved);
    assert!(
        matches!(&error, LoadError::Namespace(NamespaceCollision::Reserved { namespace }) if namespace == "INT"),
        "{error}"
    );
}

#[test]
fn a_module_the_static_check_refuses_is_not_compiled() {
    let bytes =
        wat::parse_str(r#"(module (import "env" "f" (func)) (memory (export "memory") 1))"#)
            .unwrap();
    assert!(matches!(
        load_error(&bytes),
        LoadError::Refused(Refusal::Import { .. })
    ));
    // A memory declared above the cap.
    let bytes = module_with(
        r#"(memory (export "memory") 1 17)"#,
        &encode_manifest(&manifest_in("T")).unwrap(),
        &[],
        "i64.const 0",
        "",
    );
    assert!(matches!(
        load_error(&bytes),
        LoadError::Refused(Refusal::MemoryMaximumAboveCap { .. })
    ));
}

#[test]
fn a_module_using_externref_passes_the_static_check_and_does_not_compile() {
    // The ABI admits reference types, `externref` included; this wasmtime is built without its
    // `gc` feature, which `externref` needs.
    let bytes = module(&[], "i64.const 0", "(func (param externref))");
    k_rust_hook_validate::validate(
        &bytes,
        &k_rust_hook_validate::Limits {
            memory_cap_bytes: LIMITS.memory_cap_bytes,
        },
    )
    .expect("the static check admits externref");
    let error = load_error(&bytes);
    assert!(matches!(error, LoadError::Compile(_)), "{error}");
}

/// A module whose `manifest` runs `body`.
fn manifest_module(body: &str, manifest: &[u8]) -> Vec<u8> {
    let text = format!(
        r#"(module (memory (export "memory") 1)
  (data (i32.const 0) "{}")
  (func (export "alloc") (param i32) (result i32) i32.const 0)
  (func (export "dealloc") (param i32 i32))
  (func (export "manifest") (result i64) {body})
  (func (export "evaluate") (param i32 i32) (result i64) i64.const 0))"#,
        data(manifest)
    );
    wat::parse_str(text).unwrap()
}

#[test]
fn a_manifest_that_traps_stops_or_is_malformed_refuses_the_module() {
    assert!(matches!(
        load_error(&manifest_module("unreachable", &[])),
        LoadError::Failed(_)
    ));
    assert!(matches!(
        load_error(&manifest_module("loop br 0 end unreachable", &[])),
        LoadError::Exhausted(Exhausted::Fuel)
    ));
    assert!(matches!(
        load_error(&manifest_module("i64.const 0x0000000100010000", &[])),
        LoadError::Failed(message) if message.contains("outside memory")
    ));
    assert!(matches!(
        load_error(&manifest_module("i64.const 0x0000000300000000", b"abc")),
        LoadError::UndecodableManifest(_)
    ));
    // A manifest that decodes but names an entry outside its namespaces.
    let mut invalid = manifest_in("T");
    invalid.entries[0].name = "U.f".into();
    let invalid = encode_manifest(&invalid).unwrap();
    let span = format!("i64.const {}", (invalid.len() as u64) << 32);
    assert!(matches!(
        load_error(&manifest_module(&span, &invalid)),
        LoadError::InvalidManifest(ManifestError::NameOutsideNamespaces { .. })
    ));
}

/// The toy module of k-rust-hooks-guest, as `tests/module/check.sh` builds it: from
/// `K_RUST_TOY_HOOK_MODULE`, or `hook-module-check/toy_module.stripped.wasm` in the target
/// directory this test runs from.
fn toy_module() -> Vec<u8> {
    let path = std::env::var_os("K_RUST_TOY_HOOK_MODULE").map_or_else(
        || {
            // The test binary is target/[TRIPLE/]PROFILE/deps/BINARY; check.sh writes to
            // target/hook-module-check.
            let exe = std::env::current_exe().unwrap();
            let relative = "hook-module-check/toy_module.stripped.wasm";
            exe.ancestors()
                .map(|dir| dir.join(relative))
                .find(|path| path.is_file())
                .unwrap_or_else(|| exe.ancestors().nth(3).unwrap().join(relative))
        },
        PathBuf::from,
    );
    std::fs::read(&path).unwrap_or_else(|error| {
        panic!(
            "the toy hook module {} cannot be read ({error}); build it with \
             crates/k-rust-hooks-guest/tests/module/check.sh, or name it in K_RUST_TOY_HOOK_MODULE",
            path.display()
        )
    })
}

fn toy_entry(provider: &WasmProvider, name: &str) -> EntryIndex {
    EntryIndex(
        provider
            .manifest()
            .entries
            .iter()
            .position(|entry| entry.name == name)
            .unwrap_or_else(|| panic!("the toy module serves {name}")),
    )
}

#[test]
fn the_toy_module_serves_its_entries() {
    let bytes = toy_module();
    let provider =
        WasmProvider::load(&bytes, Limits::default(), ["KRYPTO"]).expect("the toy module loads");
    assert_eq!(provider.identity(), Identity::of(&bytes));
    assert_eq!(provider.manifest().provider, "toy");
    assert_eq!(provider.manifest().namespaces, ["TOY"]);
    let names: Vec<_> = provider
        .manifest()
        .entries
        .iter()
        .map(|entry| entry.name.as_str())
        .collect();
    assert_eq!(
        names,
        ["TOY.add", "TOY.mul", "TOY.div", "TOY.reverse", "TOY.swap"]
    );

    let mut poll = Recording::default();
    let mut eval = |name: &str, readings: &[Reading]| {
        provider
            .evaluate(toy_entry(&provider, name), readings, &mut poll)
            .expect("no stop")
    };
    let ints = |a: i64, b: i64| [Reading::Value(int(a)), Reading::Value(int(b))];
    let big: BigInt = BigInt::from(1) << 200u32;
    assert_eq!(eval("TOY.add", &ints(2, 3)), Outcome::Value(int(5)));
    assert_eq!(
        eval(
            "TOY.mul",
            &[
                Reading::Value(Value::Int(big.clone())),
                Reading::Value(int(-3))
            ]
        ),
        Outcome::Value(Value::Int(big * -3))
    );
    assert_eq!(eval("TOY.div", &ints(7, -2)), Outcome::Value(int(-3)));
    assert_eq!(
        eval("TOY.div", &ints(7, 0)),
        Outcome::Undefined(Undefinedness::Stated)
    );
    assert_eq!(
        eval("TOY.add", &[Reading::Opaque, Reading::Value(int(1))]),
        Outcome::NotApplicable
    );
    assert_eq!(
        eval(
            "TOY.reverse",
            &[Reading::Value(Value::Bytes(vec![1, 2, 3]))]
        ),
        Outcome::Value(Value::Bytes(vec![3, 2, 1]))
    );
    let pair = |a: i64, b: i64| Value::Constructed {
        requirement: RequirementIndex(0),
        fields: vec![int(a), int(b)],
    };
    assert_eq!(
        eval("TOY.swap", &[Reading::Value(pair(1, 2))]),
        Outcome::Value(pair(2, 1))
    );
    // A request that breaks the host's preconditions is the glue's Failed, not a trap.
    match eval("TOY.add", &[Reading::Value(int(1))]) {
        Outcome::Failed(message) => assert!(message.starts_with("toy"), "{message}"),
        other => panic!("expected Failed, got {other:?}"),
    }
    assert_eq!((poll.checks, poll.exhausted.len()), (8, 0));
}

#[test]
fn the_toy_module_stops_on_a_small_budget() {
    let limits = Limits {
        fuel: 1_000,
        ..Limits::default()
    };
    // The manifest call already needs more than 1000 fuel.
    let error = WasmProvider::load(&toy_module(), limits, Vec::<String>::new())
        .expect_err("too little fuel");
    assert!(
        matches!(error, LoadError::Exhausted(Exhausted::Fuel)),
        "{error}"
    );
}

#[test]
fn the_toy_module_evaluates_on_several_threads() {
    let provider =
        WasmProvider::load(&toy_module(), Limits::default(), Vec::<String>::new()).unwrap();
    let add = toy_entry(&provider, "TOY.add");
    std::thread::scope(|scope| {
        for thread in 0..4 {
            let provider = &provider;
            scope.spawn(move || {
                for i in 0..20 {
                    let readings = [Reading::Value(int(thread)), Reading::Value(int(i))];
                    let outcome = provider.evaluate(add, &readings, &mut NeverStop).unwrap();
                    assert_eq!(outcome, Outcome::Value(int(thread + i)));
                }
            });
        }
    });
}

/// The rough cost of one evaluation of the toy module (`cargo test -p k-rust-hook-wasmtime --
/// --ignored --nocapture per_call_cost`).
#[test]
#[ignore = "a measurement, not a check"]
fn per_call_cost() {
    let bytes = toy_module();
    let start = Instant::now();
    let provider = WasmProvider::load(&bytes, Limits::default(), Vec::<String>::new()).unwrap();
    eprintln!("load (validate, compile, manifest): {:?}", start.elapsed());
    let add = toy_entry(&provider, "TOY.add");
    let reverse = toy_entry(&provider, "TOY.reverse");
    let readings = [Reading::Value(int(2)), Reading::Value(int(3))];
    let kib = [Reading::Value(Value::Bytes(vec![7; 1024]))];
    for (name, entry, readings) in [
        ("TOY.add", add, &readings[..]),
        ("TOY.reverse 1 KiB", reverse, &kib[..]),
    ] {
        for _ in 0..100 {
            provider.evaluate(entry, readings, &mut NeverStop).unwrap();
        }
        let calls = 2_000;
        let start = Instant::now();
        for _ in 0..calls {
            provider.evaluate(entry, readings, &mut NeverStop).unwrap();
        }
        let micros = start.elapsed().as_secs_f64() * 1e6 / f64::from(calls);
        eprintln!("{name}: {micros:.1} µs per evaluate (fresh store and instance)");
    }
    // The share of a fresh store and instance in that.
    let calls = 2_000;
    let start = Instant::now();
    for _ in 0..calls {
        let fresh = crate::instantiate(&provider.inner.pre, provider.limits());
        assert!(fresh.is_ok());
    }
    let micros = start.elapsed().as_secs_f64() * 1e6 / f64::from(calls);
    eprintln!("store and instantiation alone: {micros:.1} µs");
}
