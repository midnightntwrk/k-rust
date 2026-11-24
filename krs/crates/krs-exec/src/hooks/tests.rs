use std::fmt::Write as _;

use k_rust::backend::{Backend, BackendOptions};
use k_rust::kore::parser::parse_pattern;
use k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks::{BuiltinSort, Entry, Kind, Manifest, Outcome, Value};
use k_rust_hooks_abi::{encode_manifest, encode_outcome};
use krs_k_rust::SentenceProvenance;

use super::{HookModule, hook_table};
use crate::{ExecError, SearchOptions, backend_in_item_order, result_sort_hooks, search_backend};

mod supplied;

const INT: Kind = Kind::Sort(BuiltinSort::Int);

/// Where the hand-written modules keep the outcome bytes they return.
const OUTCOME_AT: u32 = 2048;

/// `bytes` as a WAT data string.
fn data(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut text, byte| {
        write!(text, "\\{byte:02x}").unwrap();
        text
    })
}

/// A hand-written hook module whose provider serves `namespace` with the one entry
/// `<namespace>.f(Int) -> Int`, every call of which returns `outcome`; `imports` adds items
/// before the module's own (an import makes the static check refuse it).
///
/// No item is named (`$x`): `wat` would write a `name` section, a custom section the validator
/// refuses.
fn module_in(namespace: &str, outcome: &Outcome, imports: &str) -> Vec<u8> {
    module_serving(namespace, &format!("{namespace}.f"), outcome, imports)
}

/// [`module_in`] with the one entry `entry(Int) -> Int`, a name of `namespace`.
fn module_serving(namespace: &str, entry: &str, outcome: &Outcome, imports: &str) -> Vec<u8> {
    let manifest = encode_manifest(&Manifest {
        provider: "fixture".into(),
        namespaces: vec![namespace.into()],
        entries: vec![Entry::new(entry, vec![INT], INT)],
    })
    .unwrap();
    let outcome = encode_outcome(outcome).unwrap();
    assert!(manifest.len() < OUTCOME_AT as usize);
    let text = format!(
        r#"(module
  {imports}
  (memory (export "memory") 1)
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
  (func (export "evaluate") (param i32 i32) (result i64) i64.const {outcome_span}))"#,
        manifest_data = data(&manifest),
        outcome_data = data(&outcome),
        manifest_span = (manifest.len() as u64) << 32,
        outcome_span = (outcome.len() as u64) << 32 | u64::from(OUTCOME_AT),
    );
    wat::parse_str(text).expect("valid WAT")
}

/// The module serving `FIXTURE.f`, which answers 42 whatever its argument.
fn fixture() -> HookModule {
    HookModule::new(
        "FIXTURE",
        module_in("FIXTURE", &Outcome::Value(Value::Int(BigInt::from(42))), ""),
    )
}

/// A definition whose one rule leaves `initial` for `done(FIXTURE.f(1))`.
#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
const DEFINITION: &str = r#"[]
    module MAIN
        hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        sort SortState{} []
        symbol initial{}() : SortState{} [constructor{}()]
        symbol done{}(SortInt{}) : SortState{} [constructor{}()]
        hooked-symbol Lblf{}(SortInt{}) : SortInt{} [function{}(), hook{}("FIXTURE.f")]
        axiom{} \rewrites{SortState{}}(
            \and{SortState{}}(initial{}(), \top{SortState{}}()),
            done{}(Lblf{}(\dv{SortInt{}}("1")))
        ) [label{}("go")]
    endmodule []"#;

/// A definition with no project hook, whose one rule leaves `initial` for `done(1)`.
const HOOK_FREE: &str = r#"[]
    module MAIN
        hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        sort SortState{} []
        symbol initial{}() : SortState{} [constructor{}()]
        symbol done{}(SortInt{}) : SortState{} [constructor{}()]
        axiom{} \rewrites{SortState{}}(
            \and{SortState{}}(initial{}(), \top{SortState{}}()),
            done{}(\dv{SortInt{}}("1"))
        ) [label{}("go")]
    endmodule []"#;

/// The final states of `definition` loaded with `modules`, from `initial`.
fn final_states(definition: &str, modules: &[HookModule]) -> Vec<String> {
    let table = hook_table(modules).unwrap_or_else(|error| panic!("{error}"));
    let mut backend = backend_in_item_order(
        definition,
        "MAIN",
        &SentenceProvenance::default(),
        table,
        BackendOptions::default(),
    )
    .unwrap_or_else(|error| panic!("{error}"));
    final_states_of(&mut backend)
}

fn final_states_of(backend: &mut Backend) -> Vec<String> {
    let hooks = result_sort_hooks(backend).unwrap();
    let response = search_backend(
        backend,
        parse_pattern("initial{}()").unwrap(),
        SearchOptions::default(),
    )
    .unwrap();
    response
        .states
        .iter()
        .map(|state| {
            crate::term(state.state.clone(), &hooks)
                .unwrap()
                .kore()
                .to_string()
        })
        .collect()
}

/// A definition with no project hook is loaded with the default table, and runs, in every
/// build: with a hook provider and without one.
#[test]
fn a_hook_free_definition_runs_with_the_default_table() {
    assert!(hook_table(&[]).unwrap().is_none());
    assert_eq!(
        final_states(HOOK_FREE, &[]),
        [r#"done{}(\dv{SortInt{}}("1"))"#]
    );
}

/// A build without a hook provider refuses a module as the load's failure, naming the first
/// module's namespace and identity: a declared hook is never skipped.
#[cfg(not(all(feature = "hook-modules", not(target_family = "wasm"))))]
#[test]
fn without_a_hook_provider_a_hook_module_is_refused_at_load() {
    let module = fixture();
    let expected = format!(
        "the hook module of the namespace `FIXTURE` ({}) cannot be loaded: no hook provider is available in this build (krs-exec is built without its `hook-modules` feature, or for a wasm target)",
        module.identity()
    );
    assert_eq!(refusal(std::slice::from_ref(&module)), expected);
    // Bytes no provider ever reads are refused alike: nothing is loaded.
    let other = HookModule::new("OTHER", b"not wasm".as_slice());
    assert_eq!(refusal(&[module, other]), expected);
}

/// A definition loaded with its module evaluates the project hook through it. Loaded without
/// one, no evaluator serves the hook and no equation applies, so the successor cannot be
/// simplified: the search reports the hook unsupported and claims no final state, as for any
/// hook no table serves.
#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
#[test]
fn a_definition_evaluates_a_project_hook_through_its_module() {
    assert_eq!(
        final_states(DEFINITION, &[fixture()]),
        [r#"done{}(\dv{SortInt{}}("42"))"#]
    );
    let mut backend = backend_in_item_order(
        DEFINITION,
        "MAIN",
        &SentenceProvenance::default(),
        hook_table(&[]).unwrap_or_else(|error| panic!("{error}")),
        BackendOptions::default(),
    )
    .unwrap_or_else(|error| panic!("{error}"));
    let response = search_backend(
        &mut backend,
        parse_pattern("initial{}()").unwrap(),
        SearchOptions::default(),
    )
    .unwrap();
    assert!(response.states.is_empty(), "{:?}", response.states);
    assert_eq!(
        response
            .unsupported_hooks
            .iter()
            .map(|unsupported| unsupported.hook.as_str())
            .collect::<Vec<_>>(),
        ["FIXTURE.f"]
    );
}

/// The table of a definition with modules is the default table with the modules' providers: the
/// default providers' names are still served.
#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
#[test]
fn the_table_extends_the_default_table() {
    let table = hook_table(&[fixture()])
        .unwrap()
        .expect("a table for one module");
    assert!(table.lookup("FIXTURE.f").is_some());
    for name in k_rust::k_rust_backend::hook_table::default_table_names() {
        assert!(table.lookup(name).is_some(), "{name}");
    }
    assert!(hook_table(&[]).unwrap().is_none());
}

fn refusal(modules: &[HookModule]) -> String {
    match hook_table(modules) {
        Err(ExecError::Backend(message)) => message,
        Err(other) => panic!("expected a backend error, got {other}"),
        Ok(_) => panic!("expected a refusal"),
    }
}

/// A module the loader refuses fails with the loader's diagnostic, naming the module.
#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
#[test]
fn a_refused_module_fails_with_the_loaders_diagnostic() {
    let value = Outcome::Value(Value::Int(BigInt::from(0)));
    // An import: a hook module is a pure function of its arguments.
    let imports = HookModule::new(
        "FIXTURE",
        module_in(
            "FIXTURE",
            &value,
            r#"(import "env" "clock" (func (result i64)))"#,
        ),
    );
    let message = refusal(std::slice::from_ref(&imports));
    assert!(
        message.starts_with(&format!(
            "the hook module of the namespace `FIXTURE` ({}) is refused: the module is refused: ",
            imports.identity()
        )),
        "{message}"
    );

    let message = refusal(&[HookModule::new("FIXTURE", b"not wasm".as_slice())]);
    assert!(message.contains("the module is refused: "), "{message}");

    // A namespace a default provider serves, and one an earlier module serves.
    let krypto = HookModule::new("KRYPTO", module_in("KRYPTO", &value, ""));
    if k_rust::k_rust_backend::hook_table::default_table_namespaces().any(|ns| ns == "KRYPTO") {
        let message = refusal(&[krypto]);
        assert!(
            message.ends_with(
                "the manifest serves the namespace KRYPTO, which a loaded provider already serves"
            ),
            "{message}"
        );
    }
    let again = HookModule::new("FIXTURE", module_in("FIXTURE", &value, ""));
    let message = refusal(&[fixture(), again]);
    assert!(
        message.ends_with(
            "the manifest serves the namespace FIXTURE, which a loaded provider already serves"
        ),
        "{message}"
    );

    // A manifest that serves another namespace than the package declares.
    let message = refusal(&[HookModule::new("DECLARED", module_in("SERVED", &value, ""))]);
    assert!(
        message.ends_with(
            "its manifest serves `SERVED`, and the package declares its hooks crate serves `DECLARED`"
        ),
        "{message}"
    );
}
