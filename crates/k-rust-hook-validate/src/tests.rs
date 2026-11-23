use wasmparser::{Operator, Parser};

use crate::scan::float_instruction;
use crate::{
    Exports, FloatSite, Identity, K_RUST_BUILTIN_NAMESPACES, K_RUST_LIBRARY_NAMESPACES,
    KCORE_REGISTRY_NAMESPACES, Limits, METER_EXHAUSTED_EXPORT, METER_FUEL_EXPORT, MemoryLimits,
    NamespaceCollision, PAGE_BYTES, RESERVED_EXPORTS, RESERVED_NAMESPACES, Refusal,
    check_namespaces, validate,
};

/// A cap of 16 pages (1 MiB).
const LIMITS: Limits = Limits {
    memory_cap_bytes: 16 * PAGE_BYTES,
};

/// The required exports with the right types, numbered 0 to 3 as functions.
const ABI_FUNCTIONS: &str = r#"
  (func (export "alloc") (param i32) (result i32) i32.const 0)
  (func (export "dealloc") (param i32 i32))
  (func (export "manifest") (result i64) i64.const 0)
  (func (export "evaluate") (param i32 i32) (result i64) i64.const 0)
"#;

/// The bytes of `bytes` without their custom sections (`wasm-tools strip --all`): `wat` writes
/// a `name` section whenever the text names an item.
fn strip(bytes: &[u8]) -> Vec<u8> {
    let mut stripped = bytes[..8].to_vec();
    for payload in Parser::new(0).parse_all(bytes) {
        let Some((id, range)) = payload.expect("a parsable module").as_section() else {
            continue;
        };
        if id == 0 {
            continue;
        }
        let range = usize::try_from(range.start).unwrap()..usize::try_from(range.end).unwrap();
        stripped.push(id);
        let mut len = range.len();
        loop {
            let byte = u8::try_from(len & 0x7f).unwrap();
            len >>= 7;
            if len == 0 {
                stripped.push(byte);
                break;
            }
            stripped.push(byte | 0x80);
        }
        stripped.extend_from_slice(&bytes[range]);
    }
    stripped
}

/// The module of `text`, unstripped.
fn unstripped(text: &str) -> Vec<u8> {
    wat::parse_str(text).expect("valid WAT")
}

/// The module of `text`, stripped.
fn wasm(text: &str) -> Vec<u8> {
    strip(&unstripped(text))
}

/// A hook module with `memory` as its memory declaration and `extra` after the ABI's functions.
fn hook_with_memory(memory: &str, extra: &str) -> Vec<u8> {
    wasm(&format!("(module {memory} {ABI_FUNCTIONS} {extra})"))
}

/// A hook module with a memory of 1 to 16 pages and `extra` after the ABI's functions.
fn hook(extra: &str) -> Vec<u8> {
    hook_with_memory(r#"(memory (export "memory") 1 16)"#, extra)
}

fn refusal(bytes: &[u8]) -> Refusal {
    validate(bytes, &LIMITS).expect_err("a refused module")
}

fn float_refusal(bytes: &[u8]) -> (FloatSite, String) {
    match refusal(bytes) {
        Refusal::Float {
            site, construct, ..
        } => (site, construct),
        other => panic!("expected a float refusal, got {other:?}: {other}"),
    }
}

fn invalid_message(bytes: &[u8]) -> String {
    match refusal(bytes) {
        Refusal::Invalid { message, .. } => message,
        other => panic!("expected an invalid-module refusal, got {other:?}: {other}"),
    }
}

// --- accepted modules ---

#[test]
fn a_minimal_hook_module_is_accepted_with_its_identity_memory_and_exports() {
    let bytes = hook("");
    let module = validate(&bytes, &LIMITS).expect("accepted");
    assert_eq!(module.identity, Identity::of(&bytes));
    assert_eq!(
        module.memory,
        MemoryLimits {
            minimum_pages: 1,
            maximum_pages: Some(16),
        }
    );
    assert_eq!(
        module.exports,
        Exports {
            memory: 0,
            alloc: 0,
            dealloc: 1,
            manifest: 2,
            evaluate: 3,
        }
    );
}

#[test]
fn export_indices_follow_the_function_index_space() {
    let bytes = wasm(&format!(
        r#"(module (memory (export "memory") 1) (func $helper) {ABI_FUNCTIONS})"#
    ));
    let module = validate(&bytes, &LIMITS).expect("accepted");
    assert_eq!(module.exports.alloc, 1);
    assert_eq!(module.exports.evaluate, 4);
}

#[test]
fn an_absent_maximum_is_accepted() {
    let bytes = hook_with_memory(r#"(memory (export "memory") 2)"#, "");
    let module = validate(&bytes, &LIMITS).expect("accepted");
    assert_eq!(
        module.memory,
        MemoryLimits {
            minimum_pages: 2,
            maximum_pages: None,
        }
    );
}

#[test]
fn a_maximum_equal_to_the_cap_is_accepted() {
    let bytes = hook_with_memory(r#"(memory (export "memory") 16 16)"#, "");
    validate(&bytes, &LIMITS).expect("accepted");
}

#[test]
fn every_feature_of_the_closed_set_is_accepted() {
    let bytes = hook(
        r#"
        ;; mutable globals
        (global $counter (mut i32) (i32.const 0))
        ;; sign extension
        (func $sign_ext (param i32) (result i32) local.get 0 i32.extend8_s)
        ;; multiple values: a function and a block with two results
        (func $pair (result i32 i64) i32.const 1 i64.const 2)
        (func $block_pair (result i32 i32)
          (block (result i32 i32) i32.const 1 i32.const 2))
        ;; bulk memory
        (data $passive "abc")
        (func $bulk
          (memory.copy (i32.const 0) (i32.const 8) (i32.const 4))
          (memory.fill (i32.const 0) (i32.const 0) (i32.const 4))
          (memory.init $passive (i32.const 0) (i32.const 0) (i32.const 3))
          data.drop $passive)
        ;; reference types: a funcref table, ref.func, table.get, call_indirect
        (table $functions 2 funcref)
        (elem declare func $sign_ext)
        (func $refs (result i32)
          (table.set $functions (i32.const 0) (ref.func $sign_ext))
          (drop (table.get $functions (i32.const 0)))
          (call_indirect $functions (param i32) (result i32) (i32.const 7) (i32.const 0)))
        ;; extra exports, as a Rust cdylib has
        (global (export "__heap_base") i32 (i32.const 1024))
        (global (export "__data_end") i32 (i32.const 1024))
        (export "counter" (global $counter))
        "#,
    );
    validate(&bytes, &LIMITS).expect("accepted");
}

#[test]
fn externref_is_refused() {
    let bytes = wat::parse_str(
        r#"(module (memory (export "memory") 1)
          (func (export "alloc") (param i32) (result i32) i32.const 0)
          (func (export "dealloc") (param i32 i32))
          (func (export "manifest") (result i64) i64.const 0)
          (func (export "evaluate") (param i32 i32) (result i64) i64.const 0)
          (func (param externref)))"#,
    )
    .expect("wat");
    assert!(validate(&bytes, &LIMITS).is_err());
}

// --- identity ---

#[test]
fn the_identity_is_the_sha256_digest_in_lowercase_hex() {
    let empty = Identity::of(b"");
    assert_eq!(
        empty.to_string(),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(Identity::from_hex(&empty.to_string()), Some(empty));
    assert_eq!(
        Identity::from_hex("E3B0C44298FC1C149AFBF4C8996FB92427AE41E4649B934CA495991B7852B855"),
        Some(empty)
    );
    assert_eq!(Identity::from_hex("e3b0"), None);
    assert_eq!(Identity::from_hex(&"g".repeat(64)), None);
    assert_eq!(Identity::from_digest(*empty.digest()), empty);
}

// --- imports ---

#[test]
fn an_imported_function_is_refused() {
    let bytes = wasm(&format!(
        r#"(module (import "env" "abort" (func)) (memory (export "memory") 1) {ABI_FUNCTIONS})"#
    ));
    match refusal(&bytes) {
        Refusal::Import { module, name, .. } => {
            assert_eq!((module.as_str(), name.as_str()), ("env", "abort"));
        }
        other => panic!("expected an import refusal, got {other:?}"),
    }
}

#[test]
fn an_imported_memory_or_global_is_refused() {
    for import in [
        r#"(import "env" "memory" (memory 1))"#,
        r#"(import "env" "g" (global i32))"#,
        r#"(import "env" "t" (table 1 funcref))"#,
    ] {
        let bytes = wasm(&format!(
            r#"(module {import} (memory (export "memory") 1) {ABI_FUNCTIONS})"#
        ));
        assert!(
            matches!(refusal(&bytes), Refusal::Import { .. }),
            "{import}"
        );
    }
}

// --- floats (HM-02's four controls first) ---

#[test]
fn an_f64_add_is_refused_with_its_function() {
    let (site, construct) = float_refusal(&hook(
        "(func (result i64) (drop (f64.add (f64.const 1) (f64.const 2))) i64.const 0)",
    ));
    assert_eq!(
        site,
        FloatSite::Function {
            index: 4,
            name: None
        }
    );
    // The first float instruction of the body is the first operand.
    assert_eq!(construct, "instruction F64Const");
}

#[test]
fn a_reinterpret_pair_is_refused() {
    let (site, construct) = float_refusal(&hook(
        "(func (param i64) (result i64) local.get 0 f64.reinterpret_i64 i64.reinterpret_f64)",
    ));
    assert_eq!(
        site,
        FloatSite::Function {
            index: 4,
            name: None
        }
    );
    assert_eq!(construct, "instruction F64ReinterpretI64");
}

#[test]
fn an_f32_local_is_refused() {
    let (site, construct) = float_refusal(&hook("(func (local i32 f32))"));
    assert_eq!(
        site,
        FloatSite::Function {
            index: 4,
            name: None
        }
    );
    assert_eq!(construct, "local of type f32");
}

#[test]
fn an_f64_global_is_refused() {
    let (site, construct) = float_refusal(&hook("(global f64 (f64.const 0))"));
    assert_eq!(site, FloatSite::Global { index: 0 });
    assert_eq!(construct, "global of type f64");
}

#[test]
fn a_float_parameter_or_result_is_refused_at_its_type() {
    let (site, construct) = float_refusal(&hook("(func (param i32 f32))"));
    assert!(matches!(site, FloatSite::Type { .. }), "{site:?}");
    assert_eq!(construct, "parameter of type f32");
    let (_, construct) = float_refusal(&hook("(func (result f64) unreachable)"));
    assert_eq!(construct, "result of type f64");
}

#[test]
fn an_unused_float_function_type_is_refused() {
    let bytes = wasm(&format!(
        r#"(module (type (func (param f32))) (memory (export "memory") 1) {ABI_FUNCTIONS})"#
    ));
    let (site, _) = float_refusal(&bytes);
    assert_eq!(site, FloatSite::Type { index: 0 });
}

#[test]
fn a_float_block_type_and_a_typed_select_are_refused() {
    let (_, construct) = float_refusal(&hook("(func (block (result f32) unreachable) drop)"));
    assert_eq!(construct, "block type f32");
    let (_, construct) = float_refusal(&hook(
        "(func (param i32) (result i32) (select (result i32) (local.get 0) (local.get 0) (local.get 0)))
         (func (select (result f64) (unreachable) (unreachable) (i32.const 0)) drop)",
    ));
    assert_eq!(construct, "select of type f64");
}

#[test]
fn a_float_load_store_and_conversion_are_refused() {
    for (body, expected) in [
        ("(drop (f32.load (i32.const 0)))", "instruction F32Load"),
        (
            "(f64.store (i32.const 0) (unreachable))",
            "instruction F64Store",
        ),
        (
            "(drop (i32.trunc_sat_f32_s (unreachable)))",
            "instruction I32TruncSatF32S",
        ),
        (
            "(drop (i64.trunc_f64_u (unreachable)))",
            "instruction I64TruncF64U",
        ),
        (
            "(drop (f32.convert_i32_s (i32.const 0)))",
            "instruction F32ConvertI32S",
        ),
    ] {
        let (_, construct) = float_refusal(&hook(&format!("(func {body})")));
        assert_eq!(construct, expected, "{body}");
    }
}

#[test]
fn float_instructions_are_classified_by_name() {
    for operator in [
        Operator::F32Add,
        Operator::F64Sqrt,
        Operator::F64ReinterpretI64,
        Operator::I64ReinterpretF64,
        Operator::I32TruncSatF64U,
        Operator::F32DemoteF64,
        Operator::F64Const {
            value: wasmparser::Ieee64::from(0.0),
        },
    ] {
        assert!(float_instruction(&operator).is_some(), "{operator:?}");
    }
    for operator in [
        Operator::I32Add,
        Operator::I64Extend32S,
        Operator::I32Extend8S,
        Operator::Nop,
        Operator::MemoryCopy {
            dst_mem: 0,
            src_mem: 0,
        },
        Operator::RefFunc { function_index: 0 },
    ] {
        assert!(float_instruction(&operator).is_none(), "{operator:?}");
    }
}

#[test]
fn the_validator_alone_refuses_hm02s_four_float_controls() {
    // The scan names a float first; completeness rests on wasmparser's validator with `floats`
    // off, which refuses each of HM-02's controls by itself.
    for extra in [
        "(func (drop (f64.add (f64.const 1) (f64.const 2))))",
        "(func (param i64) (result i64) local.get 0 f64.reinterpret_i64 i64.reinterpret_f64)",
        "(func (local f32))",
        "(global f64 (f64.const 0))",
    ] {
        let Err(error) =
            wasmparser::Validator::new_with_features(crate::FEATURES).validate_all(&hook(extra))
        else {
            panic!("the validator accepts {extra}");
        };
        assert!(
            error.message().contains("floating-point"),
            "{extra}: {error}"
        );
    }
}

#[test]
fn a_float_in_an_unstripped_module_is_reported_with_the_function_name() {
    let bytes = unstripped(&format!(
        r#"(module (memory (export "memory") 1) {ABI_FUNCTIONS}
            (func $uses_float (drop (f32.const 1))))"#
    ));
    let (site, _) = float_refusal(&bytes);
    assert_eq!(
        site,
        FloatSite::Function {
            index: 4,
            name: Some("uses_float".into()),
        }
    );
    assert!(
        refusal(&bytes)
            .to_string()
            .contains("function 4 (uses_float)")
    );
}

// --- start ---

#[test]
fn a_start_function_is_refused() {
    match refusal(&hook("(func $init) (start $init)")) {
        Refusal::Start { function, .. } => assert_eq!(function, 4),
        other => panic!("expected a start refusal, got {other:?}"),
    }
}

// --- memory ---

#[test]
fn no_memory_is_refused() {
    let bytes = wasm(&format!("(module {ABI_FUNCTIONS})"));
    assert_eq!(refusal(&bytes), Refusal::NoMemory);
}

#[test]
fn two_memories_are_refused() {
    let bytes = hook_with_memory(r#"(memory (export "memory") 1) (memory 1)"#, "");
    assert!(matches!(refusal(&bytes), Refusal::MultipleMemories { .. }));
}

#[test]
fn a_64_bit_memory_is_refused() {
    let bytes = hook_with_memory(r#"(memory (export "memory") i64 1)"#, "");
    assert!(matches!(refusal(&bytes), Refusal::Memory64 { .. }));
}

#[test]
fn a_shared_memory_is_refused() {
    let bytes = hook_with_memory(r#"(memory (export "memory") 1 2 shared)"#, "");
    assert!(matches!(refusal(&bytes), Refusal::SharedMemory { .. }));
}

#[test]
fn a_maximum_above_the_cap_is_refused() {
    let bytes = hook_with_memory(r#"(memory (export "memory") 1 17)"#, "");
    assert_eq!(
        refusal(&bytes),
        Refusal::MemoryMaximumAboveCap {
            maximum_pages: 17,
            cap_bytes: 16 * PAGE_BYTES,
            offset: match refusal(&bytes) {
                Refusal::MemoryMaximumAboveCap { offset, .. } => offset,
                _ => unreachable!(),
            },
        }
    );
    // The largest 32-bit maximum, against a cap that admits it, is accepted.
    let bytes = hook_with_memory(r#"(memory (export "memory") 1 65536)"#, "");
    validate(
        &bytes,
        &Limits {
            memory_cap_bytes: 1 << 32,
        },
    )
    .expect("accepted");
}

#[test]
fn a_minimum_above_the_cap_is_refused() {
    let bytes = hook_with_memory(r#"(memory (export "memory") 17)"#, "");
    assert!(matches!(
        refusal(&bytes),
        Refusal::MemoryMinimumAboveCap {
            minimum_pages: 17,
            ..
        }
    ));
}

// --- exports ---

#[test]
fn each_missing_export_is_refused() {
    for (name, text) in [
        ("memory", format!("(module (memory 1) {ABI_FUNCTIONS})")),
        (
            "manifest",
            ABI_FUNCTIONS.replace(r#"(export "manifest")"#, ""),
        ),
        (
            "evaluate",
            ABI_FUNCTIONS.replace(r#"(export "evaluate")"#, ""),
        ),
        ("alloc", ABI_FUNCTIONS.replace(r#"(export "alloc")"#, "")),
        (
            "dealloc",
            ABI_FUNCTIONS.replace(r#"(export "dealloc")"#, ""),
        ),
    ] {
        let text = if text.starts_with("(module") {
            text
        } else {
            format!(r#"(module (memory (export "memory") 1) {text})"#)
        };
        match refusal(&wasm(&text)) {
            Refusal::MissingExport { name: missing, .. } => assert_eq!(missing, name),
            other => panic!("expected {name} missing, got {other:?}"),
        }
    }
}

#[test]
fn an_export_of_the_wrong_type_is_refused() {
    let text = ABI_FUNCTIONS.replace(
        r#"(func (export "alloc") (param i32) (result i32) i32.const 0)"#,
        r#"(func (export "alloc") (param i64) (result i32) i32.const 0)"#,
    );
    let bytes = wasm(&format!(r#"(module (memory (export "memory") 1) {text})"#));
    assert_eq!(
        refusal(&bytes),
        Refusal::WrongExport {
            name: "alloc",
            expected: "a function (i32) -> i32",
            found: "a function (i64) -> i32".into(),
        }
    );
    let text = ABI_FUNCTIONS.replace(
        r#"(func (export "dealloc") (param i32 i32))"#,
        r#"(func (export "dealloc") (param i32 i32) (result i32) i32.const 0)"#,
    );
    let bytes = wasm(&format!(r#"(module (memory (export "memory") 1) {text})"#));
    assert!(matches!(
        refusal(&bytes),
        Refusal::WrongExport {
            name: "dealloc",
            ..
        }
    ));
}

#[test]
fn an_export_of_the_wrong_kind_is_refused() {
    let text = ABI_FUNCTIONS.replace(r#"(export "manifest")"#, "");
    let bytes = wasm(&format!(
        r#"(module (memory (export "memory") (export "manifest") 1) {text})"#
    ));
    assert_eq!(
        refusal(&bytes),
        Refusal::WrongExport {
            name: "manifest",
            expected: "a function () -> i64",
            found: "a memory".into(),
        }
    );
    let bytes = wasm(&format!(
        r#"(module (memory 1) (global (export "memory") i32 (i32.const 0)) {ABI_FUNCTIONS})"#
    ));
    assert!(matches!(
        refusal(&bytes),
        Refusal::WrongExport { name: "memory", .. }
    ));
}

// --- custom sections ---

#[test]
fn a_custom_section_is_refused() {
    let bytes = unstripped(&format!(
        r#"(module (@custom "target_features" "x") (memory (export "memory") 1) {ABI_FUNCTIONS})"#
    ));
    match refusal(&bytes) {
        Refusal::CustomSection { name, .. } => assert_eq!(name, "target_features"),
        other => panic!("expected a custom section refusal, got {other:?}"),
    }
}

#[test]
fn a_name_section_is_refused_and_stripping_it_is_enough() {
    let text = format!(r#"(module (memory (export "memory") 1) {ABI_FUNCTIONS} (func $named))"#);
    match refusal(&unstripped(&text)) {
        Refusal::CustomSection { name, .. } => assert_eq!(name, "name"),
        other => panic!("expected a custom section refusal, got {other:?}"),
    }
    validate(&wasm(&text), &LIMITS).expect("accepted once stripped");
}

// --- reserved exports ---

#[test]
fn the_reserved_exports_are_the_meters_names() {
    assert_eq!(METER_FUEL_EXPORT, "k_rust_meter_fuel");
    assert_eq!(METER_EXHAUSTED_EXPORT, "k_rust_meter_exhausted");
    assert_eq!(
        RESERVED_EXPORTS,
        [METER_FUEL_EXPORT, METER_EXHAUSTED_EXPORT]
    );
}

#[test]
fn each_reserved_export_is_refused_whatever_its_kind() {
    for name in RESERVED_EXPORTS {
        for item in [
            // The instrumentation's own shapes, a mutable `i64` and a mutable `i32` global, then
            // a function and a table.
            format!(r#"(global (export "{name}") (mut i64) (i64.const 0))"#),
            format!(r#"(global (export "{name}") (mut i32) (i32.const 0))"#),
            format!(r#"(func (export "{name}"))"#),
            format!(r#"(table (export "{name}") 0 funcref)"#),
        ] {
            let bytes = hook(&item);
            match refusal(&bytes) {
                Refusal::ReservedExport { name: found, .. } => assert_eq!(found, name, "{item}"),
                other => panic!("{item}: expected a reserved export refusal, got {other:?}"),
            }
        }
    }
}

#[test]
fn a_reserved_export_is_reported_after_the_required_exports_and_before_a_custom_section() {
    let reserved = format!(r#"(func (export "{METER_FUEL_EXPORT}"))"#);
    let text = ABI_FUNCTIONS.replace(r#"(export "evaluate")"#, "");
    let bytes = wasm(&format!(
        r#"(module (memory (export "memory") 1) {text} {reserved})"#
    ));
    assert!(matches!(
        refusal(&bytes),
        Refusal::MissingExport {
            name: "evaluate",
            ..
        }
    ));
    let text = format!(
        r#"(module (memory (export "memory") 1) {ABI_FUNCTIONS} (func $named (export "{METER_EXHAUSTED_EXPORT}")))"#
    );
    let unstripped = unstripped(&text);
    assert!(matches!(
        refusal(&unstripped),
        Refusal::ReservedExport {
            name: METER_EXHAUSTED_EXPORT,
            ..
        }
    ));
    // Stripping the module leaves the reserved export, and its refusal.
    assert!(matches!(
        refusal(&strip(&unstripped)),
        Refusal::ReservedExport {
            name: METER_EXHAUSTED_EXPORT,
            ..
        }
    ));
}

#[test]
fn a_name_close_to_a_reserved_export_is_accepted() {
    let bytes = hook(
        r#"(global (export "k_rust_meter_fuel_") (mut i64) (i64.const 0))
           (global (export "K_RUST_METER_EXHAUSTED") (mut i32) (i32.const 0))"#,
    );
    validate(&bytes, &LIMITS).expect("accepted");
}

#[test]
fn the_first_reserved_export_in_byte_order_is_reported() {
    let bytes = hook(&format!(
        r#"(func (export "{METER_EXHAUSTED_EXPORT}")) (func (export "{METER_FUEL_EXPORT}"))"#
    ));
    assert!(matches!(
        refusal(&bytes),
        Refusal::ReservedExport {
            name: METER_EXHAUSTED_EXPORT,
            ..
        }
    ));
}

// --- features outside the closed set, and malformed bytes ---

#[test]
fn simd_is_refused() {
    // The crate builds wasmparser without its SIMD operators, so a SIMD instruction is an
    // unknown opcode; a v128 type is refused as SIMD.
    assert!(invalid_message(&hook("(func (drop (v128.const i32x4 0 0 0 0)))")).contains("SIMD"));
    assert!(invalid_message(&hook("(func (local v128))")).contains("SIMD"));
}

#[test]
fn threads_tail_calls_exceptions_extended_const_gc_and_wide_arithmetic_are_refused() {
    for (extra, expected) in [
        ("(func (drop (i32.atomic.load (i32.const 0))))", "threads"),
        ("(func $loop (return_call $loop))", "tail calls"),
        ("(tag)", "exceptions"),
        // extended-const: an arithmetic constant expression
        (
            "(global i32 (i32.add (i32.const 1) (i32.const 2)))",
            "constant expression required",
        ),
        ("(type (struct))", "gc"),
        (
            "(func (drop (i64.add128 (i64.const 0) (i64.const 0) (i64.const 0) (i64.const 0))) drop)",
            "wide arithmetic",
        ),
    ] {
        let message = invalid_message(&hook(extra));
        assert!(message.contains(expected), "{extra}: {message}");
    }
}

#[test]
fn a_component_is_refused() {
    assert!(matches!(
        refusal(b"\0asm\x0d\x00\x01\x00"),
        Refusal::Component { offset: 0 }
    ));
}

#[test]
fn malformed_bytes_are_refused() {
    let bytes = hook("");
    invalid_message(&bytes[..bytes.len() - 3]);
    invalid_message(b"not wasm");
    invalid_message(b"");
}

// --- the refusal order ---

#[test]
fn an_import_is_reported_before_a_float_and_a_float_before_a_feature() {
    let bytes = wasm(&format!(
        r#"(module (import "env" "f" (func)) (memory (export "memory") 1) {ABI_FUNCTIONS}
            (func (drop (f32.const 0))))"#
    ));
    assert!(matches!(refusal(&bytes), Refusal::Import { .. }));
    let bytes = hook("(func (drop (f32.const 0))) (func $loop (return_call $loop))");
    assert!(matches!(refusal(&bytes), Refusal::Float { .. }));
}

#[test]
fn a_custom_section_is_reported_after_a_missing_export() {
    let text = ABI_FUNCTIONS.replace(r#"(export "manifest")"#, "");
    let bytes = unstripped(&format!(
        r#"(module (memory (export "memory") 1) {text} (func $named))"#
    ));
    assert!(matches!(
        refusal(&bytes),
        Refusal::MissingExport {
            name: "manifest",
            ..
        }
    ));
}

// --- namespaces ---

#[test]
fn the_reserved_namespaces_are_the_union_of_their_sources() {
    let mut union: Vec<&str> = K_RUST_BUILTIN_NAMESPACES
        .iter()
        .chain(&KCORE_REGISTRY_NAMESPACES)
        .chain(&K_RUST_LIBRARY_NAMESPACES)
        .copied()
        .collect();
    union.sort_unstable();
    union.dedup();
    assert_eq!(union, RESERVED_NAMESPACES);
}

/// The namespaces of the `hook(..)` attributes in `text`: an attribute key `hook` (not a key
/// ending in `-hook`, such as `smt-hook`) whose argument starts with an upper-case namespace and
/// a dot.
fn hook_attribute_namespaces(text: &str) -> std::collections::BTreeSet<String> {
    let mut namespaces = std::collections::BTreeSet::new();
    for (at, _) in text.match_indices("hook(") {
        let key_starts = text[..at]
            .chars()
            .next_back()
            .is_none_or(|before| !(before.is_ascii_alphanumeric() || "-_.".contains(before)));
        let Some((namespace, _)) = text[at + "hook(".len()..].split_once('.') else {
            continue;
        };
        let upper = namespace.starts_with(|c: char| c.is_ascii_uppercase())
            && namespace
                .chars()
                .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
        if key_starts && upper {
            namespaces.insert(namespace.to_owned());
        }
    }
    namespaces
}

#[test]
fn the_attribute_scan_reads_hook_keys_only() {
    let text = "syntax Float ::= \"--Float\" Float [function, smt-hook(fp.neg), hook(FLOAT.neg)]\n\
                syntax Bytes [hook(BYTES.Bytes)]\n\
                syntax K ::= f(K) [my-hook(OTHER.f), hook(lower.x)]";
    assert_eq!(
        hook_attribute_namespaces(text)
            .into_iter()
            .collect::<Vec<_>>(),
        ["BYTES", "FLOAT"]
    );
}

/// The library list is what the K sources k-rust ships hook beyond the other two lists, read
/// from the files, so that a namespace a new or edited builtin file brings fails this test until
/// it is reserved; and every reserved namespace is one those files hook.
#[test]
fn the_library_namespaces_are_those_the_shipped_k_sources_hook_beyond_the_other_lists() {
    let builtin = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../k-rust/builtin");
    let mut hooked = std::collections::BTreeSet::new();
    let mut files = 0_usize;
    for file in std::fs::read_dir(&builtin).unwrap() {
        let text = std::fs::read_to_string(file.unwrap().path()).unwrap();
        hooked.extend(hook_attribute_namespaces(&text));
        files += 1;
    }
    assert!(files >= 9, "{files} builtin files in {}", builtin.display());
    let beyond: Vec<&str> = hooked
        .iter()
        .map(String::as_str)
        .filter(|namespace| {
            !K_RUST_BUILTIN_NAMESPACES.contains(namespace)
                && !KCORE_REGISTRY_NAMESPACES.contains(namespace)
        })
        .collect();
    assert_eq!(beyond, K_RUST_LIBRARY_NAMESPACES);
    assert_eq!(
        hooked.iter().map(String::as_str).collect::<Vec<_>>(),
        RESERVED_NAMESPACES
    );
}

#[test]
fn every_library_namespace_is_refused() {
    let none: [&str; 0] = [];
    for namespace in K_RUST_LIBRARY_NAMESPACES {
        assert_eq!(
            check_namespaces(&["MYHOOKS", namespace], &RESERVED_NAMESPACES, none),
            Err(NamespaceCollision::Reserved {
                namespace: namespace.into()
            }),
            "{namespace}"
        );
    }
}

#[test]
fn a_reserved_or_loaded_namespace_is_refused() {
    let none: [&str; 0] = [];
    assert_eq!(
        check_namespaces(&["KRYPTO", "HASH", "SECP256K1"], &RESERVED_NAMESPACES, none),
        Ok(())
    );
    assert_eq!(
        check_namespaces(&["MYHOOKS", "INT"], &RESERVED_NAMESPACES, none),
        Err(NamespaceCollision::Reserved {
            namespace: "INT".into()
        })
    );
    assert_eq!(
        check_namespaces(&["RANGEMAP"], &RESERVED_NAMESPACES, none),
        Err(NamespaceCollision::Reserved {
            namespace: "RANGEMAP".into()
        })
    );
    let declared = vec![String::from("HASH")];
    assert_eq!(
        check_namespaces(
            &declared,
            &RESERVED_NAMESPACES,
            ["KRYPTO", "HASH", "SECP256K1"]
        ),
        Err(NamespaceCollision::Loaded {
            namespace: "HASH".into()
        })
    );
    assert_eq!(
        check_namespaces(&["MYHOOKS"], &RESERVED_NAMESPACES, ["KRYPTO"]),
        Ok(())
    );
}

// --- HM-02's spike module ---

/// HM-02's KRYPTO spike, built by `draft-personal/hook-modules-2026-11/spike/build.sh` into the
/// directory `HM02_SPIKE_DIR` names (`hook.wasm` and `hook.stripped.wasm`). It predates the ABI,
/// so it lacks `manifest` and `evaluate`; that must be its only offence.
#[test]
#[ignore = "needs HM-02's spike build; set HM02_SPIKE_DIR"]
fn the_hm02_spike_lacks_only_the_abi_exports() {
    let dir = std::env::var("HM02_SPIKE_DIR").expect("HM02_SPIKE_DIR names the build directory");
    // rustc's default memory has 17 pages and no maximum, so the cap here is 32-bit memory's.
    let limits = Limits {
        memory_cap_bytes: 1 << 32,
    };
    for file in ["hook.stripped.wasm", "hook.wasm"] {
        let bytes = std::fs::read(format!("{dir}/{file}")).expect("the spike module");
        let refusal = validate(&bytes, &limits).expect_err("no manifest export");
        assert!(
            matches!(
                refusal,
                Refusal::MissingExport {
                    name: "manifest",
                    ..
                }
            ),
            "{file}: {refusal}"
        );
    }
    let stripped = std::fs::read(format!("{dir}/hook.stripped.wasm")).unwrap();
    assert_eq!(
        Identity::of(&stripped).to_string(),
        "9c1b9d0c0c38b0d36ac7d97874fccfb6a0e686e277680e8b86da16d598e3e7d6"
    );
}
