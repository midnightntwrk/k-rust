//! A flow's hook modules (`[spec] hook_modules`, hook-modules HM-41c): admission loads each
//! module through k-rust's loader, compiles the definition admitting the modules' namespaces, and
//! every backend built for the flow evaluates the modules' hooks.
//!
//! - admitted: a flow naming a hand-made module that serves `TOY.triple` is admitted, its compile
//!   admits `TOY`, its sides carry the module by identity, and a program whose run applies
//!   `triple` ends in the module's value (`coverage`, a K-level expectation met);
//! - the same flow without the module ends elsewhere: nothing else evaluates `triple`;
//! - refused at stage `hook-modules`: a module the loader refuses (it imports a function), and a
//!   module whose bytes changed after the manifest was read (`changed`: every key of the flow
//!   names the bytes read at decode).

use kink_flow::{
    FlowCommand, FlowManifest, FrontEnd, OutputFormat, admit,
    cli::{EXIT_YES, run_command},
    coverage::CoverageOptions,
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-hook-modules-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, bytes: impl AsRef<[u8]>) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, bytes).unwrap();
}

fn on_stack<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap()
}

fn sha256_hex(bytes: &[u8]) -> String {
    kink_patch::sha256(bytes).to_string()
}

/// A hand-made hook module serving `TOY.triple(Int) -> Int`, whose `evaluate` returns 42 whatever
/// its argument: the manifest and the outcome in the ABI's encoding, at fixed addresses of its
/// memory, and the module in WAT (as k-rust's `tests/cli.rs` writes one for `krust
/// --hook-module`). `imports` is placed first, before every definition. No item is named, so
/// `wat` writes no `name` section, a custom section the validator refuses.
fn toy_hook_module(imports: &str) -> Vec<u8> {
    use k_rust_hooks::{BuiltinSort, Entry, Kind, Manifest, Outcome, Value, num_bigint::BigInt};
    const OUTCOME_AT: u64 = 2048;
    let int = Kind::Sort(BuiltinSort::Int);
    let manifest = k_rust_hooks_abi::encode_manifest(&Manifest {
        provider: "toy".into(),
        namespaces: vec!["TOY".into()],
        entries: vec![Entry::new("TOY.triple", vec![int.clone()], int)],
    })
    .unwrap();
    let outcome =
        k_rust_hooks_abi::encode_outcome(&Outcome::Value(Value::Int(BigInt::from(42)))).unwrap();
    assert!((manifest.len() as u64) < OUTCOME_AT);
    let data = |bytes: &[u8]| {
        bytes
            .iter()
            .map(|byte| format!("\\{byte:02x}"))
            .collect::<String>()
    };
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
        outcome_span = (outcome.len() as u64) << 32 | OUTCOME_AT,
    );
    wat::parse_str(text).expect("valid WAT")
}

/// `go(I)` rewrites to `triple(I)`, a function hooked to the module's `TOY.triple`.
const DEFINITION: &str = "module HOOKED-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= go(Int) [symbol(go)]
endmodule

module HOOKED
  imports HOOKED-SYNTAX
  imports INT
  syntax Int ::= triple(Int) [function, hook(TOY.triple), symbol(triple)]
  configuration <k> $PGM:Pgm </k>
  rule [go]: <k> go(I) => triple(I) ... </k>
endmodule
";

/// A K flow in a scratch directory `name` over [`DEFINITION`], naming the module file
/// `toy.wasm` (written with `module`, when given) when `with_module`, and one case: `go(1)`,
/// expected to end in 42.
fn flow(name: &str, module: Option<&[u8]>, with_module: bool) -> PathBuf {
    let dir = scratch(name);
    write(&dir.join("hooked.k"), DEFINITION);
    if let Some(bytes) = module {
        write(&dir.join("toy.wasm"), bytes);
    }
    let modules = if with_module {
        "hook_modules = [\"toy.wasm\"]\n"
    } else {
        ""
    };
    write(
        &dir.join("FLOW.toml"),
        format!(
            "[spec]\nentry = \"hooked.k\"\nmain_module = \"HOOKED\"\n\
             syntax_module = \"HOOKED-SYNTAX\"\n{modules}\n[[program]]\ncases = \"cases/*.toml\"\n"
        ),
    );
    write(
        &dir.join("cases/one.toml"),
        "[inputs]\nPGM = \"go(1)\"\n\n[expect]\nends = [\"<k> 42 </k>\"]\n",
    );
    dir
}

fn manifest(dir: &Path) -> FlowManifest {
    FlowManifest::read(&dir.join("FLOW.toml")).unwrap()
}

/// What the admission of the flow in `dir` says: the refusal's stage and reason, or, when the
/// specification is admitted, the identities of the modules its compiled baseline carries and
/// whether its compile admits the namespace `TOY`; and the admission record.
struct Admitted {
    refusal: Option<(String, String)>,
    identities: Option<Vec<String>>,
    admits_toy: bool,
    record: Value,
}

fn admission(dir: &Path) -> Admitted {
    let manifest = manifest(dir);
    on_stack(move || {
        let admission = admit(&manifest);
        let refusal = admission
            .record
            .refusal
            .as_ref()
            .map(|refusal| (refusal.stage.clone(), refusal.reason.clone()));
        let identities = admission.spec.as_ref().map(|spec| {
            spec.compiled
                .hook_modules()
                .map(|hooks| {
                    hooks
                        .modules()
                        .iter()
                        .map(|module| module.identity.clone())
                        .collect()
                })
                .unwrap_or_default()
        });
        let admits_toy = admission.spec.as_ref().is_some_and(|spec| {
            spec.compiled
                .compile_options()
                .hook_namespaces
                .as_ref()
                .is_some_and(|namespaces| namespaces.iter().any(|namespace| namespace == "TOY"))
        });
        Admitted {
            refusal,
            identities,
            admits_toy,
            record: admission.record.value(),
        }
    })
}

/// The coverage document and exit status of the flow in `dir`.
fn coverage(dir: &Path) -> (Value, u8) {
    let manifest = manifest(dir);
    on_stack(move || {
        run_command(
            &manifest,
            &FlowCommand::Coverage {
                options: CoverageOptions::default(),
                output: OutputFormat::Json,
                progress: false,
            },
            &FrontEnd::default(),
        )
    })
}

/// The row of the flow's one case in a coverage document, if the document has one.
fn case_row(document: &Value) -> Option<&Value> {
    document["programs"]
        .as_array()?
        .iter()
        .find(|row| row["id"] == "cases/one.toml")
}

/// A flow naming a module is admitted with the module: its compile admits the module's namespace,
/// its baseline carries the module by the identity the manifest read, and the record names it.
/// Its run of `go(1)` evaluates `triple(1)` through the module, so it ends in 42 and the case's
/// expectation is met.
#[test]
fn a_flow_with_a_hook_module_is_admitted_and_runs_the_modules_hook() {
    let bytes = toy_hook_module("");
    let identity = sha256_hex(&bytes);
    let dir = flow("admitted", Some(&bytes), true);

    let admitted = admission(&dir);
    assert_eq!(
        admitted.refusal, None,
        "the flow must be admitted: {:#}",
        admitted.record
    );
    assert_eq!(
        admitted.identities,
        Some(vec![identity.clone()]),
        "{:#}",
        admitted.record
    );
    assert!(admitted.admits_toy, "the compile must admit TOY");
    assert_eq!(
        admitted.record["hook_modules"],
        serde_json::json!([{"name": "toy.wasm", "sha256": identity}]),
        "{:#}",
        admitted.record
    );

    let (document, status) = coverage(&dir);
    let row = case_row(&document).unwrap_or_else(|| panic!("no case row: {document:#}"));
    assert_eq!(row["expectation"]["verdict"], "holds", "{document:#}");
    assert_eq!(row["class"], "comparable", "{document:#}");
    assert_eq!(status, EXIT_YES, "{document:#}");
}

/// Without the module the namespace is not admitted and nothing serves `TOY.triple`, so the same
/// case does not end in 42: the module is what evaluated the hook above.
#[test]
fn without_its_module_the_hook_is_not_evaluated() {
    let dir = flow("without", None, false);
    let admitted = admission(&dir);
    assert!(!admitted.admits_toy);
    assert_eq!(
        admitted.identities.unwrap_or_default(),
        Vec::<String>::new()
    );
    let (document, _) = coverage(&dir);
    assert_ne!(
        case_row(&document).map(|row| &row["expectation"]["verdict"]),
        Some(&Value::from("holds")),
        "{document:#}"
    );
}

/// A module the loader refuses (it imports a function) refuses the specification at stage
/// `hook-modules`, reason `refused`, and the record still names the module.
#[test]
fn a_module_the_loader_refuses_refuses_the_flow() {
    let bytes = toy_hook_module(r#"(import "env" "f" (func))"#);
    let dir = flow("refused", Some(&bytes), true);
    let admitted = admission(&dir);
    assert_eq!(
        admitted.refusal,
        Some(("hook-modules".into(), "refused".into())),
        "{:#}",
        admitted.record
    );
    assert_eq!(admitted.identities, None);
    assert_eq!(
        admitted.record["hook_modules"][0]["sha256"],
        sha256_hex(&bytes),
        "{:#}",
        admitted.record
    );
}

/// A module whose bytes change after the manifest was read refuses the specification at stage
/// `hook-modules`, reason `changed`: the flow's keys name the bytes read at decode.
#[test]
fn a_module_changed_after_the_manifest_was_read_refuses_the_flow() {
    let dir = flow("changed", Some(&toy_hook_module("")), true);
    let manifest = manifest(&dir);
    // Another valid module: a function more, so other bytes.
    write(&dir.join("toy.wasm"), toy_hook_module("(func)").as_slice());
    let refusal = on_stack(move || {
        admit(&manifest)
            .record
            .refusal
            .map(|refusal| (refusal.stage, refusal.reason))
    });
    assert_eq!(refusal, Some(("hook-modules".into(), "changed".into())));
}
