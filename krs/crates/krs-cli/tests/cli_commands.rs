//! End-to-end command contracts over an independently built authored crate.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use krs_compiler::testing::assert_lowering_contract;
use krs_ir::DescriptorBundle;
use krs_ir::OriginFrame;
use krs_ir::testing::assert_canonical_contract;
use krs_ir_levels::{DefinitionIr, SemanticSortRef, SemanticTheory};
use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};
use sha2::{Digest, Sha256};

const FOO_BAR: &str = include_str!("fixtures/foo-bar/src/lib.rs");
const NESTED_FUNCTION_PATTERN: &str = include_str!("fixtures/nested-function-pattern/src/lib.rs");
/// The `[package.metadata.krs]` line `NESTED_FUNCTION_PATTERN`'s `raw_k!` sentence needs.
const ALLOW_RAW_K: &str = "allow-raw-k = true\n";
/// Shared with the CLI gate, which also runs the emitted claims through the recorded `kprove --dry-run`.
const DOLLAR_IDS: &str = include_str!("../../../tests/cli/fixtures/dollar-ids/src/lib.rs");

#[test]
fn missing_timings_filename_is_rejected_before_writing_reports() {
    let commands = [
        &["run"][..],
        #[cfg(feature = "kink")]
        &["kink", "coverage"][..],
    ];
    for command in commands {
        for suffix in [
            &["--timings", "--output", "json"][..],
            &["--timings", "-h"][..],
            &["--timings"][..],
            &["--timings="][..],
        ] {
            let temporary = temp_dir();
            let output = krs_command!()
                .current_dir(temporary.path())
                .args(command)
                .args([
                    "--package",
                    "p",
                    "--definition",
                    "main",
                    "--counters",
                    "counters.json",
                ])
                .args(suffix)
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success(), "{command:?} {suffix:?}");
            assert!(
                stderr.contains("--timings requires a filename"),
                "{command:?} {suffix:?}: {stderr}"
            );
            assert!(output.stdout.is_empty(), "{command:?} {suffix:?}");
            let files = fs::read_dir(temporary.path())
                .unwrap()
                .map(|entry| entry.unwrap().file_name())
                .collect::<Vec<_>>();
            assert!(files.is_empty(), "{command:?} {suffix:?}: {files:?}");
        }
    }
}

#[test]
fn authored_fixtures_satisfy_ir_and_lowering_contracts() {
    let target = shared_fixture_target();
    for (name, source, metadata) in [
        ("foo-bar", FOO_BAR, ""),
        (
            "nested-function-pattern",
            NESTED_FUNCTION_PATTERN,
            ALLOW_RAW_K,
        ),
        ("dollar-ids", DOLLAR_IDS, ""),
    ] {
        let temporary = temp_dir();
        let manifest = materialize_fixture_with(temporary.path(), source, metadata);
        let emitted = temporary.path().join(format!("emitted-{name}"));
        let result = command(
            target.path(),
            &manifest,
            "emit-k",
            Some(&emitted),
            &["--ir"],
        );
        assert_success(&result);

        let bundle: DescriptorBundle =
            serde_json::from_slice(&fs::read(emitted.join("descriptor-bundle.json")).unwrap())
                .unwrap();
        let theory: SemanticTheory =
            serde_json::from_slice(&fs::read(emitted.join("semantic-ir.json")).unwrap()).unwrap();
        let definition: DefinitionIr =
            serde_json::from_slice(&fs::read(emitted.join("definition-ir.json")).unwrap()).unwrap();
        assert_canonical_contract(&bundle);
        assert_canonical_contract(&theory);
        assert_canonical_contract(&definition);
        let (lowered, _) = assert_lowering_contract(&theory);
        assert_eq!(lowered.definition(), &definition, "{name}");
    }
}

#[test]
fn build_accepts_rule_terms_nested_64_constructors_deep() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let term = format!("{}Tick(0){}", "Wrap(".repeat(64), ")".repeat(64));
    let source = format!(
        r#"
use krs::KResult;
use krs::builtin::{{Int, KSequence}};

krs::sorts! {{ Step: krs::KItem; }}

#[krs::constructors(sort = Step, result = KResult)]
#[krs::precedence((Tick, Wrap))]
pub enum Op {{
    #[krs::syntax("tick ( {{value}} )")]
    Tick {{ value: Int }},
    #[krs::syntax("wrap ( {{inner}} )")]
    Wrap {{ inner: Step }},
}}

#[krs::configuration]
pub struct Machine {{
    #[krs::cell]
    pub k: KSequence,
}}

impl Machine {{
    #[krs::init]
    pub fn init(#[krs::config_var(name = "PGM", main)] program: KSequence) -> Self {{
        Self {{ k: krs::k![program] }}
    }}
}}

#[rustfmt::skip]
krs::rules! {{
    for Machine;
    use Op::*;
    deep: {{ k: [Tick(0), ..], }} => {{ k: [{term}, ..], }};
}}
"#
    );
    let manifest = materialize_fixture(temporary.path(), &source);
    let mut process = krs_command!();
    fixture_build_env(&mut process, target.path());
    let output = process
        .args(["build", "--manifest-path"])
        .arg(manifest)
        .args([
            "--package",
            "krs-cli-foo-bar-fixture",
            "--definition",
            "main",
            "--output",
        ])
        .arg(temporary.path().join("built"))
        .output()
        .unwrap();
    assert_success(&output);
    assert!(temporary.path().join("built/definition.kore").is_file());
}

#[test]
fn commands_share_the_production_collection_and_definition_pipeline() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let emitted = temporary.path().join("emitted");
    let manifest = materialize_fixture(temporary.path(), FOO_BAR);

    let expand = command(target.path(), &manifest, "expand", None, &[]);
    assert_success(&expand);
    let expanded = String::from_utf8(expand.stdout).unwrap();
    assert!(
        expanded.starts_with(
            "// @generated by `krs expand`; deterministic layer-2 reference surface.\n"
        )
    );
    assert!(expanded.contains("#[krs::rule]"));
    assert!(expanded.contains("pub fn foo_to_bar"));
    assert!(!expanded.contains("\"protocol_version\""));
    assert!(!expanded.contains("inventory"));

    let check = command(target.path(), &manifest, "check", None, &[]);
    assert_success(&check);
    assert_eq!(
        check.stdout,
        b"KRS check passed: 9 descriptors, 2 semantic modules\n"
    );

    assert_check_measurement(temporary.path(), target.path(), &manifest, &check.stdout);

    assert_emission_selection(
        temporary.path(),
        target.path(),
        &manifest,
        &emitted,
        &expanded,
    );

    let unsafe_output = temporary.path().join("user-owned");
    fs::create_dir_all(&unsafe_output).unwrap();
    fs::write(unsafe_output.join("definition.k"), "user contents\n").unwrap();
    let unsafe_emit = command(
        target.path(),
        &manifest,
        "emit-k",
        Some(&unsafe_output),
        &[],
    );
    assert!(!unsafe_emit.status.success());
    assert!(
        String::from_utf8(unsafe_emit.stderr)
            .unwrap()
            .contains("refusing to replace non-KRS artifact directory")
    );
    assert_eq!(
        fs::read_to_string(unsafe_output.join("definition.k")).unwrap(),
        "user contents\n"
    );

    let native = temporary.path().join("native");
    assert_build_measurement(temporary.path(), target.path(), &manifest, &native);
    assert!(native.join("definition.kore").is_file());
    assert!(native.join("syntaxDefinition.kore").is_file());
    assert!(native.join("macros.kore").is_file());
    assert!(native.join("k2lean-sidecar.json").is_file());
    assert!(native.join(".krs-artifacts").is_file());
}

/// `emit-k` writes the K and its two maps; `--ir` adds the three IRs and changes nothing else; an
/// emission without `--ir` removes the IRs an earlier one left, which describe that emission and
/// not this one.
fn assert_emission_selection(
    temporary: &Path,
    target: &Path,
    manifest: &Path,
    emitted: &Path,
    expanded: &str,
) {
    let listing = |directory: &Path| {
        fs::read_dir(directory)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect::<std::collections::BTreeSet<_>>()
    };
    let default_set = [
        ".krs-artifacts",
        "definition.k",
        "sources.json",
        "symbols.json",
    ]
    .map(str::to_owned)
    .into_iter()
    .collect::<std::collections::BTreeSet<_>>();
    let emit_timings = temporary.join("emit-timings.json");
    let emit = command(
        target,
        manifest,
        "emit-k",
        Some(emitted),
        &["--no-reuse", "--timings", emit_timings.to_str().unwrap()],
    );
    assert_success(&emit);
    assert_eq!(
        emit.stdout,
        b"emitted definition.k, symbols.json, sources.json\n"
    );
    assert_emit_spans(&read_json(&emit_timings));
    assert_eq!(listing(emitted), default_set);
    let default_files = ["definition.k", "symbols.json", "sources.json"]
        .map(|name| fs::read(emitted.join(name)).unwrap());

    // `--ir` adds the three IRs and changes nothing else the default writes.
    let emit = command(
        target,
        manifest,
        "emit-k",
        Some(emitted),
        &["--no-reuse", "--ir"],
    );
    assert_success(&emit);
    assert_eq!(
        emit.stdout,
        b"emitted descriptor-bundle.json, semantic-ir.json, definition-ir.json, definition.k, symbols.json, sources.json\n"
    );
    for (name, default) in ["definition.k", "symbols.json", "sources.json"]
        .iter()
        .zip(&default_files)
    {
        assert_eq!(&fs::read(emitted.join(name)).unwrap(), default, "{name}");
    }
    let descriptor_bundle = fs::read_to_string(emitted.join("descriptor-bundle.json")).unwrap();
    assert_ne!(descriptor_bundle, expanded);
    let descriptor: serde_json::Value = serde_json::from_str(&descriptor_bundle).unwrap();
    assert_eq!(
        descriptor["protocol_version"],
        krs_ir::SchemaVersion::CURRENT.0
    );
    assert!(descriptor_bundle.contains("\"item_name\":\"Machine\""));
    for name in ["semantic-ir.json", "definition-ir.json"] {
        let document: serde_json::Value =
            serde_json::from_slice(&fs::read(emitted.join(name)).unwrap()).unwrap();
        assert_eq!(document["schema_version"], krs_ir::SchemaVersion::CURRENT.0);
    }
    assert!(
        fs::read_to_string(emitted.join("definition.k"))
            .unwrap()
            .contains("rule foo => bar")
    );
    assert_eq!(
        listing(emitted),
        default_set
            .iter()
            .cloned()
            .chain(krs_compiler::IR_ARTIFACTS.map(str::to_owned))
            .collect()
    );

    // An emission without `--ir` removes the IRs an earlier one left, which describe that
    // emission and not this one.
    let emit = command(target, manifest, "emit-k", Some(emitted), &["--no-reuse"]);
    assert_success(&emit);
    assert_eq!(listing(emitted), default_set);
}

/// An emission removes the `spec.k` an earlier emission into the same directory left, when its
/// own definition has no claims: that `spec.k` states the earlier definition's claims.
#[test]
fn an_emission_without_claims_removes_an_earlier_spec() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let emitted = emit_dollar_ids(target.path(), temporary.path());
    assert!(emitted.join("spec.k").is_file());
    let manifest = materialize_fixture(temporary.path(), FOO_BAR);
    let emit = command(target.path(), &manifest, "emit-k", Some(&emitted), &[]);
    assert_success(&emit);
    assert_eq!(
        emit.stdout,
        b"emitted definition.k, symbols.json, sources.json\n"
    );
    assert!(!emitted.join("spec.k").exists());
    assert!(
        fs::read_to_string(emitted.join("definition.k"))
            .unwrap()
            .contains("rule foo => bar")
    );
}

/// The subsorts of `Obj` that `source`, the foo-bar fixture with `Obj`'s
/// parents replaced, emits: each parent's name, with the authored text and
/// start byte of the origin that locates it.
fn obj_subsorts(source: &str) -> Vec<(String, String, usize)> {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    assert_ne!(source, FOO_BAR);
    let manifest = materialize_fixture(temporary.path(), source);
    let emitted = temporary.path().join("emitted");
    let emit = command(
        target.path(),
        &manifest,
        "emit-k",
        Some(&emitted),
        &["--ir"],
    );
    assert_success(&emit);
    let theory: SemanticTheory =
        serde_json::from_slice(&fs::read(emitted.join("semantic-ir.json")).unwrap()).unwrap();
    theory
        .modules()
        .iter()
        .flat_map(krs_ir_levels::SemanticModule::subsorts)
        .filter_map(|subsort| {
            let (SemanticSortRef::Declared(below), SemanticSortRef::Declared(above)) =
                (subsort.subsort(), subsort.supersort())
            else {
                return None;
            };
            if below.item_name() != "Obj" {
                return None;
            }
            let Some(OriginFrame::Ranged { range, .. }) =
                subsort.origin().origin().frames().first()
            else {
                panic!("subsort {above} has no authored origin");
            };
            let (start, end) = (range.start_byte as usize, range.end_byte as usize);
            Some((
                above.item_name().to_owned(),
                source[start..end].to_owned(),
                start,
            ))
        })
        .collect()
}

/// The foo-bar fixture with the sorts `Zed` and `Alpha`, and `Obj`'s
/// parents written `parents` with the supertraits `supertraits`.
fn obj_with_parents(parents: &str, supertraits: &str) -> String {
    FOO_BAR.replace(
        "#[krs::sort(alias = Obj, parents = [krs::KResult])]\npub trait ObjSort: krs::KResultSort {}",
        &format!(
            "krs::sorts! {{\n    Zed;\n    Alpha;\n}}\n\n#[krs::sort(alias = Obj, parents = {parents})]\npub trait ObjSort: {supertraits} {{}}"
        ),
    )
}

/// Each subsort is located at the parent path that names it, whatever order
/// the parents' stable identities sort in: `Zed` is written first and sorts
/// last.
#[test]
fn each_subsort_is_located_at_its_parent_reference() {
    let located = obj_subsorts(&obj_with_parents("[Zed, Alpha]", "ZedSort + AlphaSort"))
        .into_iter()
        .map(|(above, text, _)| (above, text))
        .collect::<Vec<_>>();
    assert_eq!(
        located,
        [
            ("Alpha".to_owned(), "Alpha".to_owned()),
            ("Zed".to_owned(), "Zed".to_owned())
        ]
    );
}

/// A sort a sort's parents name twice, by two paths or by one path written
/// again, is one supersort: one subsort sentence, located at the first
/// reference, however the other references fall around the other parents.
#[test]
fn a_parent_named_twice_is_one_subsort_at_its_first_reference() {
    let parents = "[Zed, Alpha, crate::Zed, Zed]";
    let source = obj_with_parents(parents, "ZedSort + AlphaSort + crate::ZedSort + ZedSort");
    let first = source.find(parents).unwrap() + 1;
    assert_eq!(&source[first..first + 3], "Zed");
    let located = obj_subsorts(&source);
    let [(alpha, alpha_text, _), (zed, zed_text, zed_start)] = located.as_slice() else {
        panic!("`Obj` has two supersorts, `Alpha` and `Zed`: {located:?}");
    };
    assert_eq!((alpha.as_str(), alpha_text.as_str()), ("Alpha", "Alpha"));
    assert_eq!(
        (zed.as_str(), zed_text.as_str(), *zed_start),
        ("Zed", "Zed", first)
    );
}

#[test]
fn located_collector_failure_preserves_tokens_and_removes_scratch_files() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let source = FOO_BAR.replace(
        "#[krs::sort(alias = Obj, parents = [krs::KResult])]\npub trait ObjSort: krs::KResultSort {}",
        "#[krs::sort(alias = Obj, parents = [krs::KResult, String])]\npub trait ObjSort: krs::KResultSort + Send {}",
    );
    assert_ne!(source, FOO_BAR);
    let manifest = materialize_fixture(temporary.path(), &source);
    let scratch = temporary.path().join("scratch");
    fs::create_dir(&scratch).unwrap();
    let timings_path = temporary.path().join("timings.json");
    let mut process = krs_command!();
    fixture_build_env(&mut process, target.path());
    let output = process
        .args(["check", "--message-format=json", "--manifest-path"])
        .arg(&manifest)
        .args([
            "--package",
            "krs-cli-foo-bar-fixture",
            "--definition",
            "main",
            "--timings",
        ])
        .arg(&timings_path)
        .env("CARGO_NET_OFFLINE", "true")
        .env("RUSTUP_TOOLCHAIN", "stable")
        .env("TMPDIR", &scratch)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    let diagnostics = krs_cli::DiagnosticEnvelope::from_json_lines(&stderr).unwrap();
    assert_eq!(diagnostics.len(), 1, "{stderr}");
    let diagnostic = &diagnostics[0];
    assert_eq!(diagnostic.code, "krs::collect::unresolved-type-reference");
    assert_eq!(diagnostic.stage, krs_cli::DiagnosticStage::Analysis);
    let range = diagnostic.authored_range.as_ref().unwrap();
    assert_eq!(range.file.package().k_namespace(), "ORG-KRS-CLI-FOO-BAR");
    assert_eq!(range.file.package_relative_path(), "src/lib.rs");
    assert_eq!(
        range.file.content_sha256(),
        &krs_ir::Sha256Digest::from_bytes(Sha256::digest(source.as_bytes()).into())
    );
    let start = source.find("String").unwrap();
    assert_eq!(range.start_byte as usize, start);
    assert_eq!(range.end_byte as usize, start + "String".len());
    assert!(output.stdout.is_empty());
    assert!(
        stderr.contains("Rust path `String` does not resolve to a selected KRS type declaration"),
        "{stderr}"
    );
    let timings = read_json(&timings_path);
    assert_eq!(timings["failed_span"], "collector.run");
    let leftovers = fs::read_dir(&scratch)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|name| {
            name.starts_with("krs-collector-read-set-")
                || name.starts_with("krs-collector-measure-")
                || name.starts_with("krs-collector-diagnostics-")
        })
        .collect::<Vec<_>>();
    assert!(
        leftovers.is_empty(),
        "collector scratch files remain: {leftovers:?}"
    );
}

#[test]
fn generated_source_outside_package_reports_collection_failure_and_removes_scratch_files() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let source = format!("{FOO_BAR}\ninclude!(concat!(env!(\"OUT_DIR\"), \"/generated.rs\"));\n");
    let manifest = materialize_fixture(temporary.path(), &source);
    let package = manifest.parent().unwrap();
    let generated_source = "#[krs::constructor(sort = Obj, syntax = \"baz\")] pub struct Baz;\n";
    fs::write(
        package.join("build.rs"),
        format!(
            "fn main() {{\n    let output = std::path::PathBuf::from(std::env::var_os(\"OUT_DIR\").unwrap());\n    std::fs::write(output.join(\"generated.rs\"), {generated_source:?}).unwrap();\n}}\n"
        ),
    )
    .unwrap();
    let scratch = temporary.path().join("scratch");
    fs::create_dir(&scratch).unwrap();
    let timings_path = temporary.path().join("timings.json");
    let mut process = krs_command!();
    fixture_build_env(&mut process, target.path());
    let output = process
        .args(["check", "--message-format=json", "--manifest-path"])
        .arg(&manifest)
        .args([
            "--package",
            "krs-cli-foo-bar-fixture",
            "--definition",
            "main",
            "--timings",
        ])
        .arg(&timings_path)
        .env("CARGO_NET_OFFLINE", "true")
        .env("RUSTUP_TOOLCHAIN", "stable")
        .env("TMPDIR", &scratch)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
    assert!(output.stdout.is_empty());
    // The collector's error crosses the process boundary as an envelope, with its code.
    let diagnostics = krs_cli::DiagnosticEnvelope::from_json_lines(&stderr).unwrap();
    assert_eq!(diagnostics.len(), 1, "{stderr}");
    assert_eq!(diagnostics[0].code, "krs::collect::source-outside-package");
    assert_eq!(diagnostics[0].authored_range, None);
    let message = diagnostics[0].message.as_str();
    let generated_file = message
        .strip_prefix("display file `")
        .and_then(|detail| detail.split('`').next())
        .unwrap_or_else(|| panic!("unexpected collector failure: {stderr}"));
    let generated_path = Path::new(generated_file);
    assert!(generated_path.starts_with(target.path()), "{stderr}");
    assert!(generated_path.ends_with("out/generated.rs"), "{stderr}");
    assert!(!generated_path.starts_with(package), "{stderr}");
    assert_eq!(
        fs::read_to_string(generated_path).unwrap(),
        generated_source
    );
    assert_eq!(
        message,
        format!(
            "display file `{generated_file}` is outside Cargo package `{}` (invocation at {generated_file}:1:1)",
            package.display()
        )
    );
    assert_eq!(read_json(&timings_path)["failed_span"], "collector.run");
    let leftovers = fs::read_dir(&scratch)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|name| {
            name.starts_with("krs-collector-read-set-")
                || name.starts_with("krs-collector-measure-")
                || name.starts_with("krs-collector-diagnostics-")
        })
        .collect::<Vec<_>>();
    assert!(
        leftovers.is_empty(),
        "collector scratch files remain: {leftovers:?}"
    );
}

/// `check --timings --counters` reports the whole pipeline and stable counters.
fn assert_check_measurement(temporary: &Path, target: &Path, manifest: &Path, stdout: &[u8]) {
    let timings_path = temporary.join("check-timings.json");
    let counters_path = temporary.join("check-counters.json");
    let measured = command(
        target,
        manifest,
        "check",
        None,
        &[
            "--no-reuse",
            "--timings",
            timings_path.to_str().unwrap(),
            "--counters",
            counters_path.to_str().unwrap(),
        ],
    );
    assert_success(&measured);
    assert_eq!(measured.stdout, stdout, "measurement changed stdout");
    let timings = read_json(&timings_path);
    assert_eq!(timings["schema"], "krs-timings/1");
    assert_eq!(timings["command"], "check");
    assert_eq!(timings["status"], "ok");
    assert!(timings["failed_span"].is_null());
    let ids = span_ids(&timings);
    let lowered = ids
        .iter()
        .position(|(id, _)| id == "definition.lower")
        .unwrap();
    assert_eq!(
        ids[..=lowered],
        [
            ("cargo.metadata.input", 0),
            ("host.discover", 0),
            ("cargo.metadata.runtime", 0),
            ("collector.plan", 0),
            ("collector.generate", 0),
            ("collector.build", 0),
            ("collector.run", 0),
            ("collector.exec", 1),
            ("collector.factories", 1),
            ("collector.builtins", 1),
            ("collector.resolve", 1),
            ("collector.resolve.builtins", 2),
            ("collector.resolve.intake", 2),
            ("collector.resolve.tables", 2),
            ("collector.resolve.provenance", 2),
            ("collector.resolve.payload", 2),
            ("collector.resolve.bundle", 2),
            ("collector.serialize", 1),
            ("collector.write", 1),
            ("collector.release", 1),
            ("protocol.decode", 0),
            ("semantic.lower", 0),
            ("definition.lower", 0),
        ]
        .map(|(id, depth)| (id.to_owned(), depth))
    );
    assert_check_routes(&ids[lowered + 1..]);
    assert_timing_invariants(&timings);
    let counters = read_json(&counters_path);
    assert_eq!(counters["schema"], "krs-counters/1");
    assert_eq!(counters["status"], "ok");
    let counters = &counters["counters"];
    assert_eq!(counters["result.reused"], 0);
    assert_eq!(counters["descriptors.total"], 9);
    assert_eq!(counters["semantic.modules"], 2);
    let bundle_bytes = counters["bundle.bytes"].as_u64().unwrap();
    let provenance_bytes = counters["bundle.provenance_bytes"].as_u64().unwrap();
    assert!(provenance_bytes > 0 && provenance_bytes < bundle_bytes);
    assert_eq!(
        counters["bundle.other_bytes"].as_u64().unwrap(),
        bundle_bytes - provenance_bytes
    );
    // Counters are deterministic: a second run writes the same bytes.
    let again_path = temporary.join("check-counters-again.json");
    assert_success(&command(
        target,
        manifest,
        "check",
        None,
        &["--no-reuse", "--counters", again_path.to_str().unwrap()],
    ));
    assert_eq!(
        fs::read(&counters_path).unwrap(),
        fs::read(&again_path).unwrap()
    );
}

/// `check` emits the K `emit-k` writes, without rendering the JSON artifacts,
/// then judges every native route:
/// `build`'s native judgement on each, minus `native.write`, and on
/// `native-rust` the run commands' definition load.
fn assert_check_routes(ids: &[(String, u64)]) {
    assert_eq!(
        ids.iter()
            .filter(|(_, depth)| *depth <= 1)
            .map(|(id, depth)| (id.as_str(), *depth))
            .collect::<Vec<_>>(),
        [
            ("emit_k.emit", 0),
            ("check.routes", 0),
            ("check.native-llvm", 1),
            ("check.native-rust", 1),
            ("check.load", 1),
            ("release", 0),
        ]
    );
    let route = ids
        .iter()
        .position(|(id, _)| id == "check.native-llvm")
        .unwrap();
    assert_eq!(
        ids[route + 1..]
            .iter()
            .take_while(|(_, depth)| *depth > 1)
            .filter(|(_, depth)| *depth == 2)
            .map(|(id, _)| id.as_str())
            .collect::<Vec<_>>(),
        [
            "native.adapt",
            "native.prepare",
            "native.compile",
            "native.reparse.definition",
            "native.reparse.syntax",
            "native.provenance",
        ]
    );
}

/// `emit-k` emits the K, with its maps and their checks, before it renders the
/// JSON artifacts, so an emission refusal names `emit_k.emit` and rendering
/// runs only on an emission `emit-k` accepts.
fn assert_emit_spans(timings: &serde_json::Value) {
    assert_eq!(timings["command"], "emit-k");
    assert_eq!(timings["status"], "ok");
    assert_timing_invariants(timings);
    let ids = span_ids(timings);
    let lowered = ids
        .iter()
        .position(|(id, _)| id == "definition.lower")
        .unwrap();
    assert_eq!(
        ids[lowered + 1..]
            .iter()
            .map(|(id, depth)| (id.as_str(), *depth))
            .collect::<Vec<_>>(),
        [
            ("emit_k.emit", 0),
            ("emit_k.render", 0),
            ("emit_k.write", 0),
            ("release", 0),
        ]
    );
}

/// `build --timings --counters` nests k-rust phases and counts KORE bytes.
fn assert_build_measurement(temporary: &Path, target: &Path, manifest: &Path, native: &Path) {
    let build_timings = temporary.join("build-timings.json");
    let build_counters = temporary.join("build-counters.json");
    let build = command(
        target,
        manifest,
        "build",
        Some(native),
        &[
            "--no-reuse",
            "--timings",
            build_timings.to_str().unwrap(),
            "--counters",
            build_counters.to_str().unwrap(),
        ],
    );
    assert_success(&build);
    let timings = read_json(&build_timings);
    assert_timing_invariants(&timings);
    let ids = span_ids(&timings);
    let top = ids
        .iter()
        .filter(|(_, depth)| *depth == 0)
        .map(|(id, _)| id.as_str())
        .skip_while(|id| *id != "definition.lower")
        .collect::<Vec<_>>();
    assert_eq!(
        top,
        [
            "definition.lower",
            "native.adapt",
            "native.prepare",
            "native.compile",
            "native.reparse.definition",
            "native.reparse.syntax",
            "native.provenance",
            "native.write",
            "release",
        ]
    );
    let compile = ids
        .iter()
        .position(|(id, _)| id == "native.compile")
        .unwrap();
    assert!(
        ids[compile + 1..]
            .iter()
            .take_while(|(_, depth)| *depth > 0)
            .any(|(id, depth)| id == "definition checks" && *depth == 1),
        "k-rust phases are not nested below native.compile: {ids:?}"
    );
    let counters = &read_json(&build_counters)["counters"];
    assert_eq!(counters["result.reused"], 0);
    assert_eq!(
        counters["native.bytes.definition.kore"].as_u64().unwrap(),
        fs::metadata(native.join("definition.kore")).unwrap().len()
    );
    assert_eq!(
        build.stdout,
        b"built definition.kore, syntaxDefinition.kore, macros.kore, k2lean-sidecar.json\n"
    );
}

fn read_json(path: &Path) -> serde_json::Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn span_ids(timings: &serde_json::Value) -> Vec<(String, u64)> {
    timings["spans"]
        .as_array()
        .unwrap()
        .iter()
        .map(|span| {
            (
                span["id"].as_str().unwrap().to_owned(),
                span["depth"].as_u64().unwrap(),
            )
        })
        .collect()
}

fn assert_timing_invariants(timings: &serde_json::Value) {
    let total = timings["total_wall_seconds"].as_f64().unwrap();
    let unattributed = timings["unattributed_seconds"].as_f64().unwrap();
    assert!(unattributed >= 0.0 && unattributed <= total, "{timings}");
    let spans = timings["spans"].as_array().unwrap();
    let mut previous_depth = 0;
    for span in spans {
        let depth = span["depth"].as_u64().unwrap();
        assert!(
            depth <= previous_depth + 1,
            "a span skips a level: {timings}"
        );
        assert!(span["seconds"].as_f64().unwrap() >= 0.0);
        previous_depth = depth;
    }
}

/// Emits the `$`-identifier claims fixture and returns its retained artifact directory.
fn emit_dollar_ids(target: &Path, temporary: &Path) -> PathBuf {
    let manifest = materialize_fixture(temporary, DOLLAR_IDS);
    let emitted = temporary.join("emitted");
    assert_success(&command(target, &manifest, "emit-k", Some(&emitted), &[]));
    emitted
}

#[test]
fn emitted_claims_spell_dollar_identifiers_as_tokens_and_variables_readably() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let emitted = emit_dollar_ids(target.path(), temporary.path());
    let spec = fs::read_to_string(emitted.join("spec.k")).unwrap();
    assert_eq!(
        spec,
        r#"// Generated by `krs emit-k` from krs-cli-foo-bar-fixture. Do not edit; edit the Rust sources and emit again.
// The `// KRS <package>/<file>: <item>` line above a sentence names the Rust item it comes from.
// A default label spells that item's path: `<namespace>--<module>--…--<item>`.

requires "definition.k"

module ORG-KRS-CLI-FOO-BAR-SPEC
  imports ORG-KRS-CLI-FOO-BAR

  // KRS krs-cli-foo-bar-fixture/src/lib.rs: assign_x
  claim [assign-x]:
    <k> #token("$x","Id")::Id = 1 ; ~> Tail:K => .K ~> Tail:K </k>
    <env> .Map => #token("$x","Id")::Id |-> 1 </env>
endmodule
"#
    );
    let definition = fs::read_to_string(emitted.join("definition.k")).unwrap();
    assert!(
        definition
            .contains("    <env> OldEnv:Map => OldEnv:Map [ Name:Id <- Value:Value ] </env>\n")
    );
}

/// A language whose `sum` rule reads two entries of the `mem` map; `{rule}`
/// is the rule, in the readable or the `cells!` spelling.
const TWO_ENTRY_READ: &str = r#"
use krs::builtin::{Int, KSequence, Map, int};
use krs::{KResult, Term};

krs::sorts! {
    Stmt;
    Value: Stmt + KResult;
    impl Value for Int;
}

#[krs::configuration]
pub struct Machine {
    #[krs::cell]
    pub k: KSequence,
    #[krs::cell]
    pub acc: Int,
    #[krs::cell]
    pub mem: Map<Int, Int>,
}

impl Machine {
    #[krs::init]
    pub fn init(
        #[krs::config_var(name = "PGM", main)] program: Stmt,
        acc: Int,
        mem: Map<Int, Int>,
    ) -> Self {
        Self {
            k: krs::k![program],
            acc,
            mem,
        }
    }
}

{rule}
"#;

#[test]
fn a_two_entry_map_read_emits_the_cells_rule_it_abbreviates() {
    let target = shared_fixture_target();
    let readable = r"
krs::rules! {
    for Machine;

    sum: {
        mem: { 0 -> x, 1 -> y, .. },
        acc: s,
    } => {
        acc: int::add(s, int::add(x, y)),
    };
}
";
    // `krs::map!` is the `map!` of a `cells!` entry under its qualified name.
    let cells = r#"
#[krs::rule(label = "sum")]
pub fn sum(
    x: Term<Int>,
    y: Term<Int>,
    s: Term<Int>,
    krs::cells! {
        mem: krs::configuration::Cell(krs::map![0 -> x, 1 -> y, ..]),
        acc: krs::configuration::Cell(s),
        state @ ..
    }: Machine,
) -> Machine {
    krs::cells! {
        acc: krs::configuration::Cell(int::add(s, int::add(x, y))),
        ..state
    }
}
"#;
    let emitted = [readable, cells]
        .map(|rule| emit_sum_rule(target.path(), &TWO_ENTRY_READ.replace("{rule}", rule)));
    assert_eq!(
        emitted[0],
        "  rule [sum]:\n    <mem> 0 |-> X:Int 1 |-> Y:Int ... </mem>\n    <acc> S:Int => S:Int +Int (X:Int +Int Y:Int) </acc>\n",
        "{emitted:#?}"
    );
    assert_eq!(emitted[0], emitted[1]);
}

/// `build` writes the k2lean sidecar: the declared element sorts of the
/// `mem: Map<Int, Int>` cell, by the KORE names of its label and its sorts.
#[test]
fn build_writes_the_declared_cell_types_for_k2lean() {
    let target = shared_fixture_target();
    let source = TWO_ENTRY_READ.replace(
        "{rule}",
        "krs::rules! { for Machine; sum: { acc: s, mem: { 0 -> x, .. } } => { acc: int::add(s, x) }; }",
    );
    let temporary = temp_dir();
    let manifest = materialize_fixture(temporary.path(), &source);
    let native = temporary.path().join("native");
    assert_success(&command(
        target.path(),
        &manifest,
        "build",
        Some(&native),
        &[],
    ));
    let sidecar = read_json(&native.join("k2lean-sidecar.json"));
    assert_eq!(sidecar["format"], "k2lean-krs-sidecar");
    assert_eq!(sidecar["version"], 1);
    assert_eq!(
        sidecar["cells"],
        serde_json::json!([{
            "cell": "Lbl'-LT-'mem'-GT-'",
            "krs": "mem: Map<Int, Int>",
            "collection": "Map",
            "key": "SortInt",
            "value": "SortInt",
        }])
    );
}

/// Emits a `TWO_ENTRY_READ` package and returns its `sum` rule sentence.
fn emit_sum_rule(target: &Path, source: &str) -> String {
    let temporary = temp_dir();
    let manifest = materialize_fixture(temporary.path(), source);
    let output = temporary.path().join("emitted");
    assert_success(&command(target, &manifest, "emit-k", Some(&output), &[]));
    let definition = fs::read_to_string(output.join("definition.k")).unwrap();
    let start = definition
        .find("  rule [sum]:")
        .expect("the sum rule is emitted");
    let sentence = &definition[start..];
    sentence[..sentence.find("endmodule").unwrap_or(sentence.len())].to_owned()
}

#[test]
fn expanded_map_reads_compile_back_to_the_same_rule() {
    let target = shared_fixture_target();
    // `acc` comes first in the record, while the reference `cells!` subject
    // lists the map read first; its typed binders follow the subject.
    for rule in [
        "sum: { acc: s, mem: { 0 -> x, .. } } => { acc: int::add(s, x) };",
        "sum: { acc: s, mem: { 0 -> x, 1 -> y, .. } } => { acc: int::add(s, int::add(x, y)) };",
    ] {
        let source =
            TWO_ENTRY_READ.replace("{rule}", &format!("krs::rules! {{ for Machine; {rule} }}"));
        let temporary = temp_dir();
        let manifest = materialize_fixture(temporary.path(), &source);
        let expanded = command(target.path(), &manifest, "expand", None, &[]);
        assert_success(&expanded);
        // The reference spelling names the facade `k`.
        let expanded = format!(
            "extern crate krs as k;\n{}",
            String::from_utf8(expanded.stdout).unwrap()
        );
        // The reference spelling keeps the map's other entries with `..`, as
        // the readable read does, so K writes the same `...`.
        assert_eq!(
            emit_sum_rule(target.path(), &expanded),
            emit_sum_rule(target.path(), &source),
            "{expanded}"
        );
    }
}

/// A raw identifier names the item its plain spelling names (`r#while` is `while`), so a rule's
/// identity is its unraw name: the readable clause `r#while` and the `#[krs::rule] fn r#while`
/// it abbreviates, which `krs expand` prints, are one symbol.
#[test]
fn a_raw_rule_name_is_the_same_identity_on_both_routes() {
    let target = shared_fixture_target();
    let readable = "krs::rules! { for Machine; r#while: { acc: s, mem: { 0 -> x, .. } } => { acc: int::add(s, x) }; }";
    let cells = r#"
#[krs::rule(label = "while")]
pub fn r#while(
    x: Term<Int>,
    s: Term<Int>,
    krs::cells! {
        mem: krs::configuration::Cell(krs::map![0 -> x, ..]),
        acc: krs::configuration::Cell(s),
        state @ ..
    }: Machine,
) -> Machine {
    krs::cells! { acc: krs::configuration::Cell(int::add(s, x)), ..state }
}
"#;
    let symbols = [readable, cells].map(|rule| {
        let temporary = temp_dir();
        let manifest =
            materialize_fixture(temporary.path(), &TWO_ENTRY_READ.replace("{rule}", rule));
        let output = temporary.path().join("emitted");
        assert_success(&command(
            target.path(),
            &manifest,
            "emit-k",
            Some(&output),
            &[],
        ));
        fs::read_to_string(output.join("symbols.json")).unwrap()
    });
    assert_eq!(symbols[0], symbols[1]);
}

/// Two blocks may each hold a clause `sum` under exclusive `cfg`s: Rust
/// removes the one whose `cfg` does not hold, so the definition holds one
/// rule `sum`, and `krs expand` prints the clause that rule originates in,
/// in either order of the blocks, which emits the same rule.
#[test]
fn same_named_clauses_under_exclusive_cfgs_expand_to_the_one_that_holds() {
    let target = shared_fixture_target();
    let held = "krs::rules! { for Machine; #[cfg(all())] sum: { acc: s, mem: { 0 -> x, .. } } => { acc: int::add(s, x) }; }";
    let removed = "krs::rules! { for Machine; #[cfg(any())] sum: { acc: s, mem: { 1 -> x, .. } } => { acc: int::add(x, s) }; }";
    for blocks in [[held, removed], [removed, held]] {
        let source = TWO_ENTRY_READ.replace("{rule}", &blocks.join("\n"));
        let temporary = temp_dir();
        let manifest = materialize_fixture(temporary.path(), &source);
        let expanded = command(target.path(), &manifest, "expand", None, &[]);
        assert_success(&expanded);
        let expanded = format!(
            "extern crate krs as k;\n{}",
            String::from_utf8(expanded.stdout).unwrap()
        );
        assert_eq!(expanded.matches("pub fn sum(").count(), 1, "{expanded}");
        assert!(expanded.contains("map![0 -> x, ..]"), "{expanded}");
        assert_eq!(
            emit_sum_rule(target.path(), &expanded),
            emit_sum_rule(target.path(), &source),
            "{expanded}"
        );
    }
}

/// A language whose `sum` rule reads `step` and `scale` and writes `acc`;
/// `{rule}` is the rule.
const READ_ONLY_CELLS: &str = r#"
use krs::builtin::{Int, KSequence, int};
use krs::{KResult, Term};

krs::sorts! {
    Stmt;
    Value: Stmt + KResult;
    impl Value for Int;
}

#[krs::configuration]
pub struct Machine {
    #[krs::cell]
    pub k: KSequence,
    #[krs::cell]
    pub acc: Int,
    #[krs::cell]
    pub step: Int,
    #[krs::cell]
    pub scale: Int,
}

impl Machine {
    #[krs::init]
    pub fn init(
        #[krs::config_var(name = "PGM", main)] program: Stmt,
        acc: Int,
        step: Int,
        scale: Int,
    ) -> Self {
        Self {
            k: krs::k![program],
            acc,
            step,
            scale,
        }
    }
}

{rule}
"#;

#[test]
fn a_cell_left_out_of_the_result_or_restated_unchanged_is_read_only() {
    let target = shared_fixture_target();
    let emit = |rule: &str| {
        emit_sum_rule(
            target.path(),
            &READ_ONLY_CELLS.replace("{rule}", &format!("krs::rules! {{ for Machine; {rule} }}")),
        )
    };
    // `step` is left out of the result and `scale` restated unchanged: both
    // are matched and read, and neither is rewritten.
    let readable = emit(
        "sum: { k: [n, ..], acc: a, step: d, scale: 2 } => { k: [..], acc: int::add(a, int::mul(n, d)), scale: 2 } where n: Int;",
    );
    assert_eq!(
        readable,
        "  rule [sum]:\n    <k> N:Int => .K ... </k>\n    <acc> A:Int => A:Int +Int (N:Int *Int D:Int) </acc>\n    <step> D:Int </step>\n    <scale> 2 </scale>\n",
    );
    assert_eq!(
        emit(
            "sum: { k: [n, ..], acc: a, step: d, scale: 2 } => { k: [..], acc: int::add(a, int::mul(n, d)), step: d } where n: Int;",
        ),
        readable,
    );

    // `krs expand` writes the reference rule with a subject entry and no
    // result entry for each read-only cell, and it compiles back to the
    // same rule.
    let source = READ_ONLY_CELLS.replace(
        "{rule}",
        "krs::rules! { for Machine; sum: { k: [n, ..], acc: a, step: d, scale: 2 } => { k: [..], acc: int::add(a, int::mul(n, d)) } where n: Int; }",
    );
    let temporary = temp_dir();
    let manifest = materialize_fixture(temporary.path(), &source);
    let expanded = command(target.path(), &manifest, "expand", None, &[]);
    assert_success(&expanded);
    let expanded = String::from_utf8(expanded.stdout).unwrap();
    let words = expanded.split_whitespace().collect::<Vec<_>>().join(" ");
    let (subject, result) = words
        .split_once("-> crate::Machine")
        .unwrap_or_else(|| panic!("the reference rule has a result:\n{expanded}"));
    assert!(
        subject.contains("step : k::configuration::Cell(d)"),
        "{expanded}"
    );
    assert!(
        subject.contains("scale : k::configuration::Cell(2)"),
        "{expanded}"
    );
    assert!(!result.contains("step :"), "{expanded}");
    assert!(!result.contains("scale :"), "{expanded}");
    // The reference spelling names the computation cell's tail, which K
    // writes as a variable where the readable rule writes `...`.
    let without_k = |sentence: &str| {
        sentence
            .lines()
            .filter(|line| !line.contains("<k>"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert_eq!(
        without_k(&emit_sum_rule(
            target.path(),
            &format!("extern crate krs as k;\n{expanded}")
        )),
        without_k(&readable),
        "{expanded}"
    );
}

#[test]
fn a_rule_without_the_computation_cell_that_only_reads_changes_no_cell() {
    let target = shared_fixture_target();
    for rule in [
        "idle: { acc: a, step: 1 } => { acc: a };",
        "idle: { acc: a, step: 1 } => {};",
    ] {
        let source =
            READ_ONLY_CELLS.replace("{rule}", &format!("krs::rules! {{ for Machine; {rule} }}"));
        let temporary = temp_dir();
        let manifest = materialize_fixture(temporary.path(), &source);
        let check = command(target.path(), &manifest, "check", None, &[]);
        let stderr = String::from_utf8(check.stderr).unwrap();
        assert!(!check.status.success(), "{rule} accepted:\n{stderr}");
        assert!(
            stderr.contains("krs::analysis::rule-changes-no-cell"),
            "{rule}:\n{stderr}"
        );
    }
}

/// A machine whose optional cells' templates read configuration variables: `{cells}` are
/// `Machine`'s optional fields, `{templates}` their initial content, and `{initial}` is
/// `, initial` or nothing.
const PRESENT_CELLS: &str = r#"
use krs::KResult;
use krs::builtin::{Int, KSequence};

krs::sorts! { Step: krs::KItem; }

#[krs::constructors(sort = Step, result = KResult)]
#[krs::precedence((Tick))]
pub enum Op {
    #[krs::syntax("tick")]
    Tick,
}

#[krs::cell]
pub struct Frame {
    #[krs::cell(multiplicity = "?")]
    pub saved: Option<Int>,
}

#[krs::configuration]
pub struct Machine {
    #[krs::cell]
    pub k: KSequence,
    {cells}
}

impl Machine {
    #[krs::init]
    pub fn init(
        #[krs::config_var(name = "PGM", main)] program: Step,
        #[krs::config_var(name = "START")] start: Int,
    ) -> Self {
        Self { k: krs::k![program], {templates} }
    }
}
"#;

#[test]
fn an_optional_cell_that_reads_a_configuration_variable_starts_present() {
    let target = shared_fixture_target();
    let present = |cells: &str, templates: &str| {
        let source = PRESENT_CELLS
            .replace("{cells}", cells)
            .replace("{templates}", templates);
        let temporary = temp_dir();
        let manifest = materialize_fixture(temporary.path(), &source);
        let check = command(target.path(), &manifest, "check", None, &[]);
        let stderr = String::from_utf8(check.stderr).unwrap();
        let diagnostics = krs_cli::DiagnosticEnvelope::from_json_lines(&stderr).unwrap();
        (check.status.success(), diagnostics, stderr)
    };
    let program = r#"#[krs::cell(multiplicity = "?")] pub program: Option<Step>,"#;
    let count = r#"#[krs::cell(multiplicity = "?")] pub count: Option<Int>,"#;
    let frame = r#"#[krs::cell(multiplicity = "?", nested)] pub frame: Option<Frame>,"#;

    // A template that reads `$PGM` must be there at the start, so `k::absent!` around it says
    // absent where the cell starts present: one KRS error, at the cell, and no native
    // diagnostic.
    let cells = format!("{program} {count}");
    let templates = "program: krs::absent!(program), count: Some(start)";
    let (accepted, diagnostics, stderr) = present(&cells, templates);
    assert!(!accepted, "accepted:\n{stderr}");
    assert_eq!(diagnostics.len(), 1, "{stderr}");
    let error = &diagnostics[0];
    assert_eq!(
        error.code,
        "krs::analysis::collection-config-var-without-initial"
    );
    assert_eq!(error.severity, krs_cli::DiagnosticSeverity::Error);
    assert_eq!(error.kind, krs_diagnostic::codes::CodeKind::Author);
    assert_eq!(
        error.message,
        "the `multiplicity = \"?\"` cell `program` reads a configuration variable, so it starts present although its initializer writes `k::absent!(..)`; write `Some(..)` to say so"
    );
    assert!(error.authored_range.is_some(), "{stderr}");

    // Each cell says it on its own, so a cell inside another is reported too.
    let cells = format!("{program} {count} {frame}");
    let absent = "program: krs::absent!(program), count: krs::absent!(start), frame: krs::absent!(Frame { saved: krs::absent!(start) })";
    let (accepted, diagnostics, stderr) = present(&cells, absent);
    assert!(!accepted, "accepted:\n{stderr}");
    let named = diagnostics
        .iter()
        .map(|diagnostic| {
            assert_eq!(
                diagnostic.code,
                "krs::analysis::collection-config-var-without-initial"
            );
            diagnostic.message.split('`').nth(3).unwrap()
        })
        .collect::<Vec<_>>();
    assert_eq!(named, ["program", "count", "frame", "saved"], "{stderr}");

    // Written `Some(..)`, the cells start present, KRS accepts them, and k-rust has nothing to
    // warn about.
    let templates =
        "program: Some(program), count: Some(start), frame: Some(Frame { saved: Some(start) })";
    let (accepted, diagnostics, stderr) = present(&cells, templates);
    assert!(accepted, "rejected:\n{stderr}");
    assert!(diagnostics.is_empty(), "{stderr}");

    // `initial` on an optional cell repeats what its initializer says, and is refused.
    let cells = format!(
        "{} {count} {frame}",
        program.replace(r#""?")"#, r#""?", initial)"#)
    );
    let (accepted, diagnostics, stderr) = present(&cells, templates);
    assert!(!accepted, "accepted:\n{stderr}");
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic.code == "krs::syntax::invalid-cell-attribute"
                && diagnostic
                    .message
                    .contains("repeats what its initializer says")
        }),
        "{stderr}"
    );
}

/// A machine whose rules read several computation items; `{rules}` are the
/// clauses of one readable table.
const K_PATTERNS: &str = r#"
use krs::KResult;
use krs::builtin::{Int, KSequence, int};

krs::sorts! { Step: krs::KItem; }

#[krs::constructors(sort = Step, result = KResult)]
#[krs::precedence((Load, Store, Run, Boundary, Abort))]
pub enum Op {
    #[krs::syntax("load ( {addr} )")]
    Load { addr: Int },
    #[krs::syntax("store ( {addr} )")]
    Store { addr: Int },
    #[krs::syntax("run ( {n} )")]
    Run { n: Int },
    #[krs::syntax("boundary")]
    Boundary,
    #[krs::syntax("abort ( {code} )")]
    Abort { code: Int },
}

#[krs::configuration]
pub struct Machine {
    #[krs::cell]
    pub k: KSequence,
    #[krs::cell]
    pub acc: Int,
    #[krs::cell]
    pub left: Int,
}

impl Machine {
    #[krs::init]
    pub fn init(#[krs::config_var(name = "PGM", main)] program: KSequence, acc: Int, left: Int) -> Self {
        Self { k: krs::k![program], acc, left }
    }
}

#[rustfmt::skip]
krs::rules! {
    for Machine;
    use Op::*;
    {rules}
}
"#;

/// The emitted K sentence labelled `label`.
/// The emitted rule labelled `label`, up to the next rule, the `// KRS` line above it, or the
/// end of the module.
fn emitted_rule(definition: &str, label: &str) -> String {
    let start = definition
        .find(&format!("  rule [{label}]:"))
        .unwrap_or_else(|| panic!("rule {label} is emitted:\n{definition}"));
    let sentence = &definition[start..];
    let end = ["\n  rule ", "\n  // KRS "]
        .iter()
        .filter_map(|next| sentence[1..].find(next).map(|end| end + 1))
        .min()
        .or_else(|| sentence.find("endmodule"))
        .unwrap_or(sentence.len());
    sentence[..end].trim_end().to_owned()
}

fn emit_definition(target: &Path, source: &str) -> String {
    let temporary = temp_dir();
    let manifest = materialize_fixture(temporary.path(), source);
    let output = temporary.path().join("emitted");
    assert_success(&command(target, &manifest, "emit-k", Some(&output), &[]));
    fs::read_to_string(output.join("definition.k")).unwrap()
}

fn check_failure(target: &Path, source: &str) -> String {
    let temporary = temp_dir();
    let manifest = materialize_fixture(temporary.path(), source);
    let check = command(target, &manifest, "check", None, &[]);
    let stderr = String::from_utf8(check.stderr).unwrap();
    assert!(!check.status.success(), "accepted:\n{source}");
    stderr
}

const K_PATTERN_RULES: &str = "
    store: { k: [v, Store { addr: a }, ..], acc: s } => { k: [..], acc: int::add(s, int::add(v, a)) } where v: Int;
    start: { k: [Run { n }], left: _ } => { k: [Op::Boundary], left: n };
    abort: { k: [Abort { code: c }, _ignored], acc: _ } => { k: [], acc: c };
    idle: { k: [], left: n } => { k: [Op::Boundary], left: int::add(n, 1) };
    tick: { k: [Op::Boundary, ..], left: n } => { left: int::sub(n, 1) };
    wake: { k: [Load { addr: a }, Op::Boundary, ..], acc: _ } => { k: [Load { addr: a }, Op::Boundary, ..], acc: a };
";

#[test]
fn readable_k_patterns_match_several_items_a_whole_cell_or_only_read() {
    // `wake` restates its items unchanged, which only reads them, as `tick`
    // does by leaving `k` out of its result.
    let target = shared_fixture_target();
    let source = K_PATTERNS.replace("{rules}", K_PATTERN_RULES);
    let definition = emit_definition(target.path(), &source);
    let rules = ["store", "start", "abort", "idle", "tick", "wake"]
        .map(|label| emitted_rule(&definition, label))
        .join("\n");
    assert_eq!(
        rules,
        "  rule [store]:\n    <k> V:Int ~> store ( A:Int ) => .K ... </k>\n    <acc> S:Int => S:Int +Int (V:Int +Int A:Int) </acc>\n\
         \x20 rule [start]:\n    <k> run ( N:Int ) => boundary </k>\n    <left> _:Int => N:Int </left>\n\
         \x20 rule [abort]:\n    <k> abort ( C:Int ) ~> _Ignored:KItem => .K </k>\n    <acc> _:Int => C:Int </acc>\n\
         \x20 rule [idle]:\n    <k> .K => boundary </k>\n    <left> N:Int => N:Int +Int 1 </left>\n\
         \x20 rule [tick]:\n    <k> boundary ... </k>\n    <left> N:Int => N:Int -Int 1 </left>\n\
         \x20 rule [wake]:\n    <k> load ( A:Int ) ~> boundary ... </k>\n    <acc> _:Int => A:Int </acc>",
    );

    // `krs expand` writes each as a `cells!` rule that compiles back to the
    // same rules; a rule that rewrites an open pattern keeps the rest of the
    // cell with `..` on both sides, as the readable rule does.
    let temporary = temp_dir();
    let manifest = materialize_fixture(temporary.path(), &source);
    let expanded = command(target.path(), &manifest, "expand", None, &[]);
    assert_success(&expanded);
    let expanded = String::from_utf8(expanded.stdout).unwrap();
    let words = expanded.split_whitespace().collect::<Vec<_>>().join(" ");
    for reference in [
        "k : k::configuration::KCell(v, crate ::Op::Store(a), ..)",
        "k : k::configuration::KCell(..)",
        "k : k::configuration::KCell(crate ::Op::Run(n))",
        "k : k::configuration::KCell(crate ::Op::Abort(c), _ignored)",
        "k : k::configuration::KCell(), left : k::configuration::Cell(n), state @ ..",
        "k : k::configuration::KCell(crate ::Op::Boundary, ..)",
    ] {
        assert!(words.contains(reference), "{reference}:\n{expanded}");
    }
    let reference = emit_definition(
        target.path(),
        &format!("extern crate krs as k;\n{expanded}"),
    );
    for label in ["store", "start", "abort", "idle", "tick", "wake"] {
        assert_eq!(
            emitted_rule(&reference, label),
            emitted_rule(&definition, label),
            "{expanded}"
        );
    }
}

#[test]
fn readable_k_patterns_overlap_only_where_one_computation_matches_both() {
    let target = shared_fixture_target();
    // An unnarrowed item binder is any item, so `load(1) ~> store(2)` matches both.
    let stderr = check_failure(
        target.path(),
        &K_PATTERNS.replace(
            "{rules}",
            "store: { k: [v, Store { addr: a }, ..], acc: s } => { k: [..], acc: int::add(s, a) };
             load: { k: [Load { addr: a }, ..], acc: _ } => { k: [..], acc: a };",
        ),
    );
    assert!(
        stderr.contains("krs::analysis::overlapping-rule-heads"),
        "{stderr}"
    );
    // A whole one-item cell and a pattern of at least two items never meet.
    let source = K_PATTERNS.replace(
        "{rules}",
        "store: { k: [v, Store { addr: a }, ..], acc: s } => { k: [..], acc: int::add(s, int::add(v, a)) } where v: Int;
         load: { k: [Load { addr: a }, ..], acc: _ } => { k: [..], acc: a };
         start: { k: [Run { n }], left: _ } => { k: [Op::Boundary], left: n };
         run_more: { k: [Run { n }, Op::Boundary, ..], left: _ } => { k: [..], left: n };",
    );
    emit_definition(target.path(), &source);
    let stderr = check_failure(
        target.path(),
        &K_PATTERNS.replace(
            "{rules}",
            "start: { k: [Run { n }], left: _ } => { k: [Op::Boundary], left: n };
             run_any: { k: [Run { n }, ..], left: _ } => { k: [..], left: n };",
        ),
    );
    assert!(
        stderr.contains("krs::analysis::overlapping-rule-heads"),
        "{stderr}"
    );
}

#[test]
fn readable_k_patterns_that_change_nothing_or_heat_a_whole_cell_are_rejected() {
    let target = shared_fixture_target();
    for (rules, code) in [
        (
            "same: { k: [Run { n }, ..] } => { k: [Run { n }, ..] };",
            "krs::analysis::rule-changes-no-cell",
        ),
        (
            "read: { k: [Run { n }, Op::Boundary, ..] } => {};",
            "krs::analysis::rule-changes-no-cell",
        ),
        (
            "#[krs::rule(cool, hole = h)] cool: { k: [h, Store { addr: a }] } => { k: [Load { addr: a }] } where h: Int;",
            "krs::analysis::invalid-heat-cool",
        ),
    ] {
        let stderr = check_failure(target.path(), &K_PATTERNS.replace("{rules}", rules));
        assert!(stderr.contains(code), "{rules}:\n{stderr}");
    }
}

fn command(
    target: &Path,
    manifest: &Path,
    command: &str,
    output: Option<&Path>,
    arguments: &[&str],
) -> Output {
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    process
        .arg(command)
        .arg("--message-format=json")
        .args(arguments)
        .args(["--manifest-path"])
        .arg(manifest)
        .args([
            "--package",
            "krs-cli-foo-bar-fixture",
            "--definition",
            "main",
        ]);
    if let Some(output) = output {
        process.arg("--output").arg(output);
    }
    process.output().unwrap()
}

fn materialize_fixture(temporary: &Path, source: &str) -> PathBuf {
    materialize_fixture_with(temporary, source, "")
}

/// Writes the fixture package with `metadata`'s lines added to its `[package.metadata.krs]`.
fn materialize_fixture_with(temporary: &Path, source: &str, metadata: &str) -> PathBuf {
    let project = temporary.join("language");
    fs::create_dir_all(project.join("src")).unwrap();
    fs::write(project.join("src/lib.rs"), source).unwrap();
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    let krs_literal = serde_json::to_string(krs.to_str().unwrap()).unwrap();
    let manifest = format!(
        "[package]\nname = \"krs-cli-foo-bar-fixture\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nkrs = {{ path = {krs_literal} }}\n\n[package.metadata.krs]\nk-namespace = \"ORG-KRS-CLI-FOO-BAR\"\n{metadata}\n[package.metadata.krs.definitions.main]\n\n[workspace]\n"
    );
    fs::write(project.join("Cargo.toml"), manifest).unwrap();
    project.join("Cargo.toml")
}

fn assert_success(output: &Output) {
    assert!(
        output.status.success(),
        "command failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn successful_build_forwards_native_warnings_and_replays_them_from_cache() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let source = format!(
        r##"{FOO_BAR}
#[krs::function(
    total,
    sort = krs::builtin::Bytes,
    syntax = "#sha256({{value}})",
    hook = krypto::sha256_raw,
)]
pub struct Sha256Digest {{
    pub value: krs::Term<krs::builtin::Bytes>,
}}
"##
    );
    let manifest = materialize_fixture(temporary.path(), &source);
    let native = temporary.path().join("native");
    let timings = temporary.path().join("timings.json");
    let run = || {
        command(
            target.path(),
            &manifest,
            "build",
            Some(&native),
            &["--backend", "llvm", "--timings", timings.to_str().unwrap()],
        )
    };
    let first = run();
    assert_success(&first);
    assert_eq!(
        first.stdout,
        b"built definition.kore, syntaxDefinition.kore, macros.kore, k2lean-sidecar.json\n"
    );
    let stderr = String::from_utf8(first.stderr.clone()).unwrap();
    let diagnostics = krs_cli::DiagnosticEnvelope::from_json_lines(&stderr).unwrap();
    assert_eq!(diagnostics.len(), 1, "{stderr}");
    assert_eq!(diagnostics[0].code, "UnadmittedHookNamespace");
    assert_eq!(
        diagnostics[0].severity,
        krs_cli::DiagnosticSeverity::Warning
    );
    assert_eq!(
        diagnostics[0].message,
        "hook namespace `KRYPTO` of `hook(KRYPTO.sha256raw)` is neither builtin nor selected with --hook-namespaces; the production compiles as an unhooked function"
    );
    assert_eq!(diagnostics[0].kind, krs_diagnostic::codes::CodeKind::Author);
    assert_eq!(
        diagnostics[0].help,
        [
            "KRS has no `--hook-namespaces`: `--backend llvm` admits no plugin hook namespace, and `--backend haskell` admits those its backend implements"
        ]
    );
    assert_eq!(
        diagnostics[0]
            .authored_range
            .as_ref()
            .unwrap()
            .file
            .package_relative_path(),
        "src/lib.rs"
    );
    let cached = run();
    assert_success(&cached);
    assert_eq!(cached.stdout, first.stdout);
    assert_eq!(cached.stderr, first.stderr);
    assert!(
        span_ids(&read_json(&timings))
            .iter()
            .any(|(id, _)| id == "result.reuse")
    );
    // `check` runs the same native judgement, so it reports the same warnings.
    let check = command(
        target.path(),
        &manifest,
        "check",
        None,
        &["--backend", "llvm"],
    );
    assert_success(&check);
    assert_eq!(check.stderr, first.stderr);
}

/// The native frontend judges a `raw_k!` sentence, which KRS does not read; its refusal of the
/// fixture's raw equation is the author's, located at the sentence's text.
#[test]
fn native_rejection_reports_the_authored_rust_item_on_every_backend() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = materialize_fixture_with(temporary.path(), NESTED_FUNCTION_PATTERN, ALLOW_RAW_K);
    let start = NESTED_FUNCTION_PATTERN.find("krs::raw_k!(").unwrap() + "krs::raw_k!(".len();
    let end = start + NESTED_FUNCTION_PATTERN[start..].find(");").unwrap();

    for backend in ["haskell", "llvm"] {
        let native = temporary.path().join(backend);
        let timings_path = temporary.path().join(format!("{backend}-timings.json"));
        let build = command(
            target.path(),
            &manifest,
            "build",
            Some(&native),
            &[
                "--backend",
                backend,
                "--timings",
                timings_path.to_str().unwrap(),
            ],
        );
        let timings = read_json(&timings_path);
        assert_eq!(timings["status"], "failed", "{backend}");
        assert_eq!(timings["failed_span"], "native.compile", "{backend}");
        assert_timing_invariants(&timings);
        let ids = span_ids(&timings);
        assert!(
            ids.iter()
                .any(|(id, depth)| id == "native.diagnostics" && *depth == 0)
        );
        let compile = ids
            .iter()
            .position(|(id, _)| id == "native.compile")
            .unwrap();
        assert!(
            ids.get(compile + 1).is_some_and(|(_, depth)| *depth == 1),
            "{backend}: the failed native.compile lost the k-rust stages that ran: {ids:?}"
        );
        let stderr = String::from_utf8(build.stderr).unwrap();
        assert!(!build.status.success(), "{backend} accepted:\n{stderr}");
        assert!(build.stdout.is_empty(), "{backend}");
        assert!(!native.exists(), "{backend} wrote artifacts");
        let lines = stderr.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 2, "{backend}:\n{stderr}");
        let warning: serde_json::Value = serde_json::from_str(lines[0]).unwrap();
        assert_eq!(warning["code"], "krs::semantic::raw-k", "{stderr}");
        assert_eq!(warning["severity"], "warning", "{stderr}");
        let diagnostic: serde_json::Value = serde_json::from_str(lines[1]).unwrap();
        assert_eq!(diagnostic["schema_version"], 2, "{stderr}");
        assert_eq!(diagnostic["kind"], "author", "{stderr}");
        assert_eq!(diagnostic["stage"], "native", "{stderr}");
        assert_eq!(diagnostic["code"], "IllegalFunctionOnLhs", "{stderr}");
        assert_eq!(diagnostic["severity"], "error", "{stderr}");
        let range = &diagnostic["authored_range"];
        assert_eq!(
            range["file"]["package"]["cargo_name"],
            "krs-cli-foo-bar-fixture"
        );
        assert_eq!(range["file"]["package_relative_path"], "src/lib.rs");
        assert_eq!(range["start_byte"], start, "{stderr}");
        assert_eq!(range["end_byte"], end, "{stderr}");

        // `check --backend B` predicts `build --backend B`: it refuses the
        // definition with the same diagnostic, from the same native stage.
        let check_timings_path = temporary
            .path()
            .join(format!("{backend}-check-timings.json"));
        let check = command(
            target.path(),
            &manifest,
            "check",
            None,
            &[
                "--backend",
                backend,
                "--timings",
                check_timings_path.to_str().unwrap(),
            ],
        );
        let check_stderr = String::from_utf8(check.stderr).unwrap();
        assert!(!check.status.success(), "check {backend} accepted");
        assert!(check.stdout.is_empty(), "check {backend}");
        assert_eq!(check_stderr, stderr, "check {backend}");
        assert_eq!(
            read_json(&check_timings_path)["failed_span"],
            "native.compile",
            "check {backend}"
        );
    }

    // Without --backend, `check` reports the refusal of the first route with a
    // note that every native route refuses the definition.
    let check = command(target.path(), &manifest, "check", None, &[]);
    let stderr = String::from_utf8(check.stderr).unwrap();
    assert!(!check.status.success(), "{stderr}");
    let diagnostics = krs_cli::DiagnosticEnvelope::from_json_lines(&stderr).unwrap();
    assert_eq!(diagnostics.len(), 2, "{stderr}");
    assert_eq!(diagnostics[0].code, "krs::semantic::raw-k");
    assert_eq!(diagnostics[1].code, "IllegalFunctionOnLhs");
    assert!(
        diagnostics[1]
            .notes
            .last()
            .is_some_and(|note| note.starts_with("every native route refuses this definition")),
        "{stderr}"
    );
}

/// A precedence tier names its variants, whether or not a variant writes its own syntax: `Baz`,
/// with the default template, joins the tier's group as `Qux` does.
#[test]
fn a_variant_without_a_syntax_attribute_joins_its_precedence_tier() {
    let target = shared_fixture_target();
    let source = format!(
        "{FOO_BAR}
#[krs::constructors(sort = Obj, result = krs::KResult)]
#[krs::precedence((Baz, Qux))]
pub enum Fam {{
    Baz,
    #[krs::syntax(\"qux\")]
    Qux,
}}
"
    );
    let definition = emit_definition(target.path(), &source);
    let group = |production: &str| {
        let line = definition
            .lines()
            .find(|line| line.trim_start().starts_with(production))
            .unwrap_or_else(|| panic!("no `{production}`:\n{definition}"));
        let start = line.find("group(").expect("a group attribute") + "group(".len();
        line[start..line[start..].find(')').unwrap() + start].to_owned()
    };
    assert_eq!(
        group("syntax Obj ::= \"Baz\""),
        group("syntax Obj ::= \"qux\"")
    );
}

/// The fixture's raw equation, authored as a KRS equation.
const TWIST_TWICE: &str = "#[krs::equation]
fn twist_twice(
    krs::term![Twist(Twist(value))]: krs::Term<krs::builtin::Int>,
) -> krs::Term<krs::builtin::Int> {
    value
}
";

/// KRS refuses the equation the native frontend refuses in `raw_k!`, before lowering, at the
/// inner application: an equation matches its argument patterns as written, and `Twist` is a
/// function, so the pattern `Twist(Twist(value))` describes a term that never occurs.
#[test]
fn a_function_below_an_equation_s_root_is_refused_at_the_inner_application() {
    let target = shared_fixture_target();
    let (prefix, _) = NESTED_FUNCTION_PATTERN.split_once("krs::raw_k!(").unwrap();
    let source = format!("{prefix}{TWIST_TWICE}");
    let stderr = check_failure(target.path(), &source);
    let errors = stderr
        .lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .filter(|diagnostic| diagnostic["severity"] == "error")
        .collect::<Vec<_>>();
    assert_eq!(errors.len(), 1, "{stderr}");
    assert_eq!(
        errors[0]["code"], "krs::analysis::function-in-pattern",
        "{stderr}"
    );
    let start = source.find("Twist(Twist(").unwrap() + "Twist(".len();
    let range = &errors[0]["authored_range"];
    assert_eq!(range["start_byte"], start, "{stderr}");
    assert_eq!(range["end_byte"], start + "Twist".len(), "{stderr}");
}

/// An existential rule result, which concrete (LLVM) execution cannot run.
const RULE_EXISTENTIAL: &str = r#"
use krs::KItem;
use krs::builtin::{Int, KSequence};

krs::sorts! {
    Exp: KItem;
    impl Exp for Int;
}

#[krs::configuration]
pub struct Machine {
    #[krs::cell]
    pub k: KSequence,
}

impl Machine {
    #[krs::init]
    pub fn init(pgm: Exp) -> Self {
        Self { k: krs::k![pgm] }
    }
}

#[krs::rule(label = "zero-to-unknown")]
#[krs::exists(x: Int)]
pub fn zero_to_unknown(
    krs::cells! { k: krs::configuration::KCell(0, tail @ ..), state @ .. }: Machine,
) -> Machine {
    krs::cells! { k: krs::configuration::KCell(x, ..tail), ..state }
}
"#;

#[test]
fn check_warns_where_one_route_lacks_a_feature_another_builds() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = materialize_fixture(temporary.path(), RULE_EXISTENTIAL);
    let refusal = "route `native-llvm` refuses this definition";

    let build = command(
        target.path(),
        &manifest,
        "build",
        Some(&temporary.path().join("llvm")),
        &["--backend", "llvm"],
    );
    let build_stderr = String::from_utf8(build.stderr).unwrap();
    assert!(!build.status.success(), "{build_stderr}");
    assert!(build_stderr.contains(refusal), "{build_stderr}");

    // Without --backend, a feature one route lacks and the other builds is that
    // route's documented limit: `check` judges the route that builds it, passes,
    // and warns with the refusal, naming the commands of each route. The
    // refusing route is not compiled.
    let all_timings = temporary.path().join("check-timings.json");
    let all = command(
        target.path(),
        &manifest,
        "check",
        None,
        &["--no-reuse", "--timings", all_timings.to_str().unwrap()],
    );
    let all_stderr = String::from_utf8(all.stderr).unwrap();
    assert_success_with(all.status, &all_stderr);
    assert!(
        String::from_utf8(all.stdout)
            .unwrap()
            .starts_with("KRS check passed: "),
        "{all_stderr}"
    );
    let warnings = krs_cli::DiagnosticEnvelope::from_json_lines(&all_stderr).unwrap();
    let limit = warnings
        .iter()
        .find(|warning| warning.code == "krs::capability::unavailable")
        .unwrap_or_else(|| panic!("no capability warning:\n{all_stderr}"));
    assert_eq!(limit.severity, krs_cli::DiagnosticSeverity::Warning);
    assert!(limit.message.contains(refusal), "{all_stderr}");
    assert_eq!(
        limit.notes.last().map(String::as_str),
        Some(
            "only `native-llvm` refuses it, the route of `krs build --backend llvm`; `native-rust`, the route of `krs build --backend haskell`, `krs run`, `krs search`, and `krs prove`, builds it"
        ),
        "{all_stderr}"
    );
    let ids = span_ids(&read_json(&all_timings));
    assert!(
        ids.iter().any(|(id, _)| id == "check.native-rust"),
        "{ids:?}"
    );
    assert!(
        !ids.iter().any(|(id, _)| id == "check.native-llvm"),
        "check compiled the route that lacks the feature: {ids:?}"
    );
    // `--backend llvm` predicts exactly `build --backend llvm`.
    let llvm = command(
        target.path(),
        &manifest,
        "check",
        None,
        &["--backend", "llvm", "--no-reuse"],
    );
    assert!(!llvm.status.success());
    assert_eq!(String::from_utf8(llvm.stderr).unwrap(), build_stderr);

    // The haskell route runs existential results: `check --backend haskell`
    // compiles natively, loads the definition as `krs run` does, and passes.
    let haskell_timings = temporary.path().join("haskell-check-timings.json");
    let haskell = command(
        target.path(),
        &manifest,
        "check",
        None,
        &[
            "--backend",
            "haskell",
            "--no-reuse",
            "--timings",
            haskell_timings.to_str().unwrap(),
        ],
    );
    let haskell_stderr = String::from_utf8(haskell.stderr).unwrap();
    assert_success_with(haskell.status, &haskell_stderr);
    assert!(
        !haskell_stderr.contains("krs::capability::unavailable"),
        "{haskell_stderr}"
    );
    let ids = span_ids(&read_json(&haskell_timings));
    assert!(
        ids.iter()
            .any(|(id, depth)| id == "native.compile" && *depth == 2)
    );
    assert!(
        ids.iter()
            .any(|(id, depth)| id == "check.load" && *depth == 1)
    );
}

/// `KRS_CHECK_AGREEMENT=1` runs the commands a check judges and fails on any
/// disagreement; it holds for a default check that warns of the LLVM route's
/// refusal and a passing narrowed one.
#[test]
fn check_agrees_with_the_commands_it_judges() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = materialize_fixture(temporary.path(), RULE_EXISTENTIAL);

    for arguments in [&["--no-reuse"][..], &["--no-reuse", "--backend", "haskell"]] {
        let mut process = krs_command!();
        fixture_build_env(&mut process, target.path());
        let agreed = process
            .args(["check", "--manifest-path"])
            .arg(&manifest)
            .args([
                "--package",
                "krs-cli-foo-bar-fixture",
                "--definition",
                "main",
            ])
            .args(arguments)
            .env("KRS_CHECK_AGREEMENT", "1")
            .output()
            .unwrap();
        let stderr = String::from_utf8(agreed.stderr).unwrap();
        assert!(agreed.status.success(), "{stderr}");
        assert!(!stderr.contains("KRS_CHECK_AGREEMENT"), "{stderr}");
    }
}

fn assert_success_with(status: std::process::ExitStatus, stderr: &str) {
    assert!(status.success(), "command failed:\n{stderr}");
}
