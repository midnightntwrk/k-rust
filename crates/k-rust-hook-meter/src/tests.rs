use k_rust_hook_validate::{Identity, Limits, Refusal, validate};
use wasm_encoder::{Module as Encoder, RawSection};
use wasmparser::{ExternalKind, Parser, Payload};
use wasmtime::{Engine, Instance, Module, Store, Trap, Val};

use crate::{
    CostModel, EXHAUSTED_EXPORT, FUEL_EXPORT, Instrumented, MeterError, MeterExports, TrapCause,
    instrument,
};

const LIMITS: Limits = Limits {
    memory_cap_bytes: 256 << 20,
};

/// `wat` as a module with its custom sections removed: `wat` writes a `name` section for named
/// items, which the validator refuses.
fn module(wat: &str) -> Vec<u8> {
    strip(&wat::parse_str(wat).unwrap())
}

fn strip(bytes: &[u8]) -> Vec<u8> {
    let mut module = Encoder::new();
    for payload in Parser::new(0).parse_all(bytes) {
        let payload = payload.unwrap();
        if let Payload::CustomSection(_) = payload {
            continue;
        }
        if let Some((id, range)) = payload.as_section() {
            let range = usize::try_from(range.start).unwrap()..usize::try_from(range.end).unwrap();
            module.section(&RawSection {
                id,
                data: &bytes[range],
            });
        }
    }
    module.finish()
}

/// A module of the ABI's shape: `alloc` bumps a global from 1024, `dealloc` and `manifest` do
/// nothing useful, and `evaluate` is `evaluate` (locals 0 and 1 are its parameters, `$p` and
/// `$len`). `extra` adds module fields.
fn abi_module(evaluate: &str, extra: &str) -> Vec<u8> {
    module(&format!(
        r#"(module
            (memory (export "memory") 1)
            (global $heap (mut i32) (i32.const 1024))
            (func (export "alloc") (param $len i32) (result i32)
              (global.get $heap)
              (global.set $heap (i32.add (global.get $heap) (local.get $len))))
            (func (export "dealloc") (param i32 i32))
            (func (export "manifest") (result i64) (i64.const 0))
            (func (export "evaluate") (param $p i32) (param $len i32) (result i64)
              {evaluate})
            {extra})"#
    ))
}

fn meter(bytes: &[u8]) -> Instrumented {
    instrument(bytes, &LIMITS, CostModel::OperatorsAndBulkLengths).unwrap()
}

/// How a call ended.
#[derive(Debug, PartialEq)]
enum End {
    /// It returned these results (as `i64`s), with this fuel left (`None` uninstrumented).
    Returned(Vec<i64>, Option<i64>),
    /// It trapped with the exhausted flag set.
    Fuel,
    /// It trapped with the flag clear (or uninstrumented).
    Trap,
}

/// Calls `name` with `args` in a fresh instance of `bytes` under an engine without wasmtime's
/// fuel; sets the meter's fuel to `fuel` first, when given.
fn call(bytes: &[u8], name: &str, args: &[i64], fuel: Option<i64>) -> End {
    let engine = Engine::default();
    let module = Module::new(&engine, bytes).unwrap();
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[]).unwrap();
    let meter = instance.get_global(&mut store, FUEL_EXPORT);
    if let Some(fuel) = fuel {
        meter.unwrap().set(&mut store, Val::I64(fuel)).unwrap();
    }
    let func = instance.get_func(&mut store, name).unwrap();
    let ty = func.ty(&store);
    let args: Vec<Val> = ty
        .params()
        .zip(args)
        .map(|(ty, &arg)| match ty {
            wasmtime::ValType::I32 => Val::I32(i32::try_from(arg).unwrap()),
            _ => Val::I64(arg),
        })
        .collect();
    let mut results = vec![Val::I32(0); ty.results().len()];
    match func.call(&mut store, &args, &mut results) {
        Ok(()) => End::Returned(
            results
                .iter()
                .map(|val| match val {
                    Val::I32(value) => i64::from(*value),
                    Val::I64(value) => *value,
                    other => panic!("an unexpected result {other:?}"),
                })
                .collect(),
            meter.map(|global| global.get(&mut store).unwrap_i64()),
        ),
        Err(error) => {
            assert!(error.downcast_ref::<Trap>().is_some(), "{error:?}");
            let flag = instance
                .get_global(&mut store, EXHAUSTED_EXPORT)
                .map_or(0, |global| global.get(&mut store).unwrap_i32());
            match TrapCause::of_flag(flag) {
                TrapCause::Fuel => End::Fuel,
                TrapCause::Module => End::Trap,
            }
        }
    }
}

/// The fuel a call of `name` on `args` consumed, given plenty.
fn consumed(bytes: &[u8], name: &str, args: &[i64]) -> i64 {
    const PLENTY: i64 = 1 << 40;
    match call(bytes, name, args, Some(PLENTY)) {
        End::Returned(_, Some(left)) => PLENTY - left,
        other => panic!("{name}{args:?} ended {other:?}"),
    }
}

/// Every control construct of the feature set: nested loops, loops with parameters (multiple
/// values), `if`/`else` with a parameter, `br_table`, dead code after a branch (with a loop in
/// it), direct and indirect recursion, memory, bulk memory (one as a loop's first operator) and a
/// `select` on a `funcref`.
const WORKOUT: &str = r#"
    (type $unary (func (param i64) (result i64)))
    (table 2 funcref)
    (elem (i32.const 0) func $fib $triangle)
    (func $fib (export "fib") (param $n i64) (result i64)
      (if (result i64) (i64.lt_u (local.get $n) (i64.const 2))
        (then (local.get $n))
        (else
          (i64.add
            (call $fib (i64.sub (local.get $n) (i64.const 1)))
            (call_indirect (type $unary) (i64.sub (local.get $n) (i64.const 2)) (i32.const 0))))))
    (func $triangle (export "triangle") (param $n i64) (result i64) (local $sum i64) (local $k i64)
      (block $out
        (loop $outer
          (br_if $out (i64.eqz (local.get $n)))
          (local.get $n)
          (loop $inner (param i64)
            (local.set $sum (i64.add (local.get $sum) (i64.const 1)))
            (local.tee $k (i64.sub (i64.const 1)))
            (br_if $inner (i64.ne (local.get $k) (i64.const 0)))
            (drop))
          (local.set $n (i64.sub (local.get $n) (i64.const 1)))
          (br $outer)
          (loop $dead (br $dead))))
      (local.get $sum))
    (func $classify (export "classify") (param $k i32) (result i32)
      (block $c (block $b (block $a
        (br_table $a $b $c (local.get $k)))
        (return (i32.const 10)))
        (return (i32.const 20)))
      (i32.const 30))
    (func $both (export "both") (param $k i32) (result i32)
      (i32.const 3)
      (if (param i32) (result i32) (local.get $k)
        (then (i32.const 4) (i32.mul))
        (else (i32.const 5) (i32.add))))
    (func $memory (export "memory_sum") (param $n i32) (result i32) (local $i i32) (local $sum i32)
      (memory.fill (i32.const 4096) (i32.const 7) (local.get $n))
      (memory.copy (i32.const 8192) (i32.const 4096) (local.get $n))
      (block $done
        (loop $add
          (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $sum
            (i32.add (local.get $sum) (i32.load8_u offset=8192 (local.get $i))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $add)))
      (local.get $sum))
    (func $pick (export "pick") (param $k i32) (result i32)
      (ref.is_null (select (result funcref) (ref.null func) (ref.func $fib) (local.get $k))))
    (func $count (export "count") (param $n i32) (result i32) (local $i i32)
      (loop $l
        (local.tee $i (i32.add (local.get $i) (i32.const 1)))
        (br_if $l (i32.lt_u (local.get $n))))
      (local.get $i))
    (func (export "fill_rounds") (param $k i32) (result i32)
      (i32.const 0) (i32.const 9) (i32.const 100)
      (loop $l (param i32 i32 i32)
        (memory.fill)
        (local.tee $k (i32.sub (local.get $k) (i32.const 1)))
        (if (then (br $l (i32.const 0) (i32.const 9) (i32.const 100)))))
      (local.get $k))
    (func (export "fill") (param $n i32) (memory.fill (i32.const 0) (i32.const 0) (local.get $n)))
    (func (export "copy") (param $n i32) (memory.copy (i32.const 0) (i32.const 1) (local.get $n)))
    (func (export "seven") (result i64) (i64.const 7))
    (func (export "spin") (loop $l (br $l)))
    (func $down (export "down") (call $down))
    (func (export "crash") (param $n i32) (result i32)
      (drop (call $count (local.get $n)))
      (unreachable))
    (func (export "divide") (param $n i32) (result i32)
      (i32.div_u (i32.const 1) (local.get $n)))
"#;

fn workout() -> Vec<u8> {
    abi_module("(i64.const 0)", WORKOUT)
}

/// The global section of `bytes` and its exports: (name, kind, index).
fn exports(bytes: &[u8]) -> Vec<(String, ExternalKind, u32)> {
    let mut found = Vec::new();
    for payload in Parser::new(0).parse_all(bytes) {
        if let Payload::ExportSection(reader) = payload.unwrap() {
            for export in reader {
                let export = export.unwrap();
                found.push((export.name.into(), export.kind, export.index));
            }
        }
    }
    found
}

/// The validator refuses an instrumented module only for the meter's own exports, which it
/// reserves so that no module can supply them: every check it makes before that one (the scan's
/// imports, floats and sizes, the memory, the required exports and their shapes) still passes.
fn refused_only_for_the_meter_exports(bytes: &[u8]) {
    match validate(bytes, &LIMITS) {
        Err(Refusal::ReservedExport { name, .. }) => assert_eq!(name, FUEL_EXPORT),
        other => panic!("expected the reserved meter export, got {other:?}"),
    }
}

#[test]
fn the_instrumented_module_passes_the_static_check_but_for_the_meter_exports() {
    let original = workout();
    let instrumented = meter(&original);
    refused_only_for_the_meter_exports(&instrumented.bytes);
    assert_eq!(instrumented.validated.identity, Identity::of(&original));
    assert_ne!(Identity::of(&instrumented.bytes), Identity::of(&original));
    assert_eq!(
        instrumented.exports,
        MeterExports {
            fuel: FUEL_EXPORT,
            exhausted: EXHAUSTED_EXPORT,
        }
    );
    assert_eq!(instrumented.cost_model, CostModel::OperatorsAndBulkLengths);
    // The module's one global is 0, so the meter's are 1 and 2; every original export is kept.
    let mut expected = exports(&original);
    expected.push((FUEL_EXPORT.into(), ExternalKind::Global, 1));
    expected.push((EXHAUSTED_EXPORT.into(), ExternalKind::Global, 2));
    assert_eq!(exports(&instrumented.bytes), expected);
    // One charge per function (19), per loop (7, the dead one included) and per bulk operation (5).
    assert_eq!(instrumented.charges, 19 + 7 + 5);
}

#[test]
fn instrumenting_is_deterministic() {
    let original = workout();
    assert_eq!(meter(&original), meter(&original));
}

#[test]
fn a_module_without_globals_gets_a_global_section() {
    let original = module(
        r#"(module
            (memory (export "memory") 1)
            (func (export "alloc") (param i32) (result i32) (i32.const 1024))
            (func (export "dealloc") (param i32 i32))
            (func (export "manifest") (result i64) (i64.const 0))
            (func (export "evaluate") (param i32 i32) (result i64) (i64.const 42)))"#,
    );
    let instrumented = meter(&original);
    refused_only_for_the_meter_exports(&instrumented.bytes);
    let meter_exports: Vec<_> = exports(&instrumented.bytes).into_iter().skip(5).collect();
    assert_eq!(
        meter_exports,
        [
            (FUEL_EXPORT.into(), ExternalKind::Global, 0),
            (EXHAUSTED_EXPORT.into(), ExternalKind::Global, 1),
        ]
    );
    assert_eq!(
        call(&instrumented.bytes, "evaluate", &[0, 0], Some(100)),
        End::Returned(vec![42], Some(98))
    );
}

#[test]
fn a_terminating_module_returns_what_it_returns_without_instrumentation() {
    let original = workout();
    let instrumented = meter(&original).bytes;
    let calls: &[(&str, &[i64])] = &[
        ("fib", &[0]),
        ("fib", &[1]),
        ("fib", &[15]),
        ("triangle", &[0]),
        ("triangle", &[1]),
        ("triangle", &[30]),
        ("classify", &[0]),
        ("classify", &[1]),
        ("classify", &[2]),
        ("classify", &[9]),
        ("both", &[0]),
        ("both", &[1]),
        ("memory_sum", &[0]),
        ("memory_sum", &[300]),
        ("pick", &[0]),
        ("pick", &[1]),
        ("count", &[0]),
        ("count", &[50]),
        ("fill_rounds", &[1]),
        ("fill_rounds", &[4]),
        ("fill", &[1000]),
        ("copy", &[1000]),
        ("seven", &[]),
        ("evaluate", &[0, 0]),
        ("alloc", &[16]),
    ];
    for &(name, args) in calls {
        let End::Returned(plain, None) = call(&original, name, args, None) else {
            panic!("{name}{args:?} did not return uninstrumented");
        };
        let End::Returned(metered, Some(_)) = call(&instrumented, name, args, Some(1 << 40)) else {
            panic!("{name}{args:?} did not return instrumented");
        };
        assert_eq!(metered, plain, "{name}{args:?}");
    }
    assert_eq!(
        call(&original, "triangle", &[30], None),
        End::Returned(vec![30 * 31 / 2], None)
    );
}

#[test]
fn the_fuel_consumed_is_the_cost_model() {
    let instrumented = meter(&workout()).bytes;
    // `i64.const 7`, `end`: one region of two operators.
    assert_eq!(consumed(&instrumented, "seven", &[]), 2);
    // `count`: the function region is `loop`, `local.get`, `end` (3); the loop's region is
    // `local.get`, `i32.const`, `i32.add`, `local.tee`, `local.get`, `i32.lt_u`, `br_if`, `end`
    // (8), entered once per iteration, `max(n, 1)` times.
    for n in [0, 1, 5, 100] {
        assert_eq!(
            consumed(&instrumented, "count", &[n]),
            3 + 8 * n.max(1),
            "count({n})"
        );
    }
    // A bulk operation costs its operator and its length: `i32.const`, `i32.const`, `local.get`,
    // `memory.fill`, `end`, and `n`.
    for n in [0, 1, 60_000] {
        assert_eq!(consumed(&instrumented, "fill", &[n]), 5 + n, "fill({n})");
    }
    // `fill_rounds`: the function region is three `i32.const`, `loop`, `local.get`, `end` (6); the
    // loop's is `memory.fill`, `local.get`, `i32.const`, `i32.sub`, `local.tee`, `if`, three
    // `i32.const`, `br`, two `end` (12), and each round fills 100 bytes.
    for k in [1, 3] {
        assert_eq!(
            consumed(&instrumented, "fill_rounds", &[k]),
            6 + k * (12 + 100),
            "fill_rounds({k})"
        );
    }
    // A call needing N completes under N and exhausts under N - 1.
    for (name, args) in [
        ("fib", &[12][..]),
        ("triangle", &[9]),
        ("memory_sum", &[40]),
        ("count", &[7]),
        ("fill_rounds", &[3]),
        ("copy", &[500]),
    ] {
        let needed = consumed(&instrumented, name, args);
        assert!(
            matches!(
                call(&instrumented, name, args, Some(needed)),
                End::Returned(_, Some(0))
            ),
            "{name}{args:?} under {needed}"
        );
        assert_eq!(
            call(&instrumented, name, args, Some(needed - 1)),
            End::Fuel,
            "{name}{args:?} under {}",
            needed - 1
        );
    }
}

#[test]
fn a_looping_module_exhausts_its_fuel() {
    let instrumented = meter(&workout()).bytes;
    for fuel in [0, 1, 100, 100_000] {
        assert_eq!(call(&instrumented, "spin", &[], Some(fuel)), End::Fuel);
    }
    // Unbounded recursion with no loop is charged per call, and runs out of fuel before the
    // engine's stack.
    assert_eq!(call(&instrumented, "down", &[], Some(2_000)), End::Fuel);
    // A loop that would end, given too little.
    assert_eq!(
        call(&instrumented, "count", &[1_000_000], Some(1_000)),
        End::Fuel
    );
    // One bulk operation whose length exceeds the fuel, though its operators do not.
    assert_eq!(
        call(&instrumented, "copy", &[60_000], Some(1_000)),
        End::Fuel
    );
}

#[test]
fn the_meter_fails_closed() {
    let instrumented = meter(&workout()).bytes;
    // A fresh instance whose fuel nobody set has none.
    assert_eq!(call(&instrumented, "seven", &[], None), End::Fuel);
    // A negative fuel (a `BigInt` of 2^63 or more, wrapped) is none, the most negative included.
    for fuel in [-1, i64::MIN] {
        assert_eq!(call(&instrumented, "seven", &[], Some(fuel)), End::Fuel);
    }
    assert_eq!(
        call(&instrumented, "seven", &[], Some(i64::MAX)),
        End::Returned(vec![7], Some(i64::MAX - 2))
    );
}

#[test]
fn a_module_that_traps_by_itself_reads_as_a_trap() {
    let original = workout();
    let instrumented = meter(&original).bytes;
    assert_eq!(call(&original, "crash", &[20], None), End::Trap);
    assert_eq!(
        call(&instrumented, "crash", &[20], Some(1 << 40)),
        End::Trap
    );
    assert_eq!(
        call(&instrumented, "divide", &[0], Some(1 << 40)),
        End::Trap
    );
    assert_eq!(
        call(&instrumented, "divide", &[1], Some(1 << 40)),
        End::Returned(vec![1], Some((1 << 40) - 4))
    );
    // The same trap, given too little fuel to reach it, is a stop.
    assert_eq!(call(&instrumented, "crash", &[20], Some(50)), End::Fuel);
}

#[test]
fn a_module_exporting_a_meter_name_is_refused() {
    for name in [FUEL_EXPORT, EXHAUSTED_EXPORT] {
        let original = abi_module("(i64.const 0)", &format!(r#"(func (export "{name}"))"#));
        assert!(matches!(
            instrument(&original, &LIMITS, CostModel::OperatorsAndBulkLengths),
            Err(MeterError::Refused(Refusal::ReservedExport { name: found, .. })) if found == name
        ));
    }
}

#[test]
fn a_module_the_validator_refuses_is_refused() {
    let no_evaluate = module(
        r#"(module
            (memory (export "memory") 1)
            (func (export "alloc") (param i32) (result i32) (i32.const 0))
            (func (export "dealloc") (param i32 i32))
            (func (export "manifest") (result i64) (i64.const 0)))"#,
    );
    assert!(matches!(
        instrument(&no_evaluate, &LIMITS, CostModel::OperatorsAndBulkLengths),
        Err(MeterError::Refused(Refusal::MissingExport {
            name: "evaluate",
            ..
        }))
    ));
    // A module naming global 1, which it lacks, would name the meter's fuel once instrumented:
    // it is invalid as given, and refused.
    let refuel = abi_module("(global.set 1 (i64.const 1000000)) (i64.const 0)", "");
    assert!(matches!(
        instrument(&refuel, &LIMITS, CostModel::OperatorsAndBulkLengths),
        Err(MeterError::Refused(Refusal::Invalid { .. }))
    ));
}

#[test]
fn a_trap_cause_is_read_from_the_flag() {
    assert_eq!(TrapCause::of_flag(0), TrapCause::Module);
    assert_eq!(TrapCause::of_flag(1), TrapCause::Fuel);
    assert_eq!(TrapCause::of_flag(-1), TrapCause::Fuel);
}

/// A module built by rustc (`K_RUST_HOOK_METER_MODULE`, a stripped module such as KRYPTO's
/// `krypto.stripped.wasm`, from `crates/k-rust-hooks-krypto-module/tests/module/check.sh`): its
/// instrumented form passes the static check but for the meter exports, and returns the same manifest and the same outcome
/// bytes as the original for a `Bytes` argument on every entry index up to 32.
#[test]
#[ignore = "needs K_RUST_HOOK_METER_MODULE, a built hook module"]
fn a_built_module_behaves_the_same_instrumented() {
    let path = std::env::var("K_RUST_HOOK_METER_MODULE").unwrap();
    let original = std::fs::read(path).unwrap();
    let instrumented = meter(&original);
    refused_only_for_the_meter_exports(&instrumented.bytes);
    eprintln!(
        "{} bytes, instrumented {} bytes, {} charges",
        original.len(),
        instrumented.bytes.len(),
        instrumented.charges
    );
    const BUDGET: i64 = 1 << 40;
    let engine = Engine::default();
    let run = |bytes: &[u8], request: Option<&[u8]>, metered: bool| -> (Vec<u8>, i64) {
        let module = Module::new(&engine, bytes).unwrap();
        let mut store = Store::new(&engine, ());
        let instance = Instance::new(&mut store, &module, &[]).unwrap();
        if metered {
            let fuel = instance.get_global(&mut store, FUEL_EXPORT).unwrap();
            fuel.set(&mut store, Val::I64(BUDGET)).unwrap();
        }
        let memory = instance.get_memory(&mut store, "memory").unwrap();
        let span = match request {
            None => instance
                .get_typed_func::<(), i64>(&mut store, "manifest")
                .unwrap()
                .call(&mut store, ())
                .unwrap(),
            Some(request) => {
                let len = i32::try_from(request.len()).unwrap();
                let ptr = instance
                    .get_typed_func::<i32, i32>(&mut store, "alloc")
                    .unwrap()
                    .call(&mut store, len)
                    .unwrap();
                memory
                    .write(&mut store, usize::try_from(ptr).unwrap(), request)
                    .unwrap();
                instance
                    .get_typed_func::<(i32, i32), i64>(&mut store, "evaluate")
                    .unwrap()
                    .call(&mut store, (ptr, len))
                    .unwrap()
            }
        };
        let span = u64::from_ne_bytes(span.to_ne_bytes());
        let ptr = usize::try_from(span & 0xffff_ffff).unwrap();
        let len = usize::try_from(span >> 32).unwrap();
        let bytes = memory.data(&store)[ptr..ptr + len].to_vec();
        let left = if metered {
            let fuel = instance.get_global(&mut store, FUEL_EXPORT).unwrap();
            BUDGET - fuel.get(&mut store).unwrap_i64()
        } else {
            0
        };
        (bytes, left)
    };
    let (manifest, _) = run(&original, None, false);
    let (metered, consumed) = run(&instrumented.bytes, None, true);
    assert_eq!(metered, manifest);
    eprintln!("manifest: {} bytes, {consumed} fuel", manifest.len());
    for entry in 0u32..32 {
        // A request of `entry` on one reading, `Value(Bytes("abc"))`.
        let mut request = entry.to_le_bytes().to_vec();
        request.extend([1, 0, 0, 0, 0x00, 0x02, 3, 0, 0, 0, b'a', b'b', b'c']);
        let (outcome, _) = run(&original, Some(&request), false);
        let (metered, consumed) = run(&instrumented.bytes, Some(&request), true);
        assert_eq!(metered, outcome, "entry {entry}");
        eprintln!(
            "entry {entry}: {} outcome bytes, {consumed} fuel",
            outcome.len()
        );
    }
}
