//! FLOW.toml decoding (flow F-02 deliverable 2): defaults, values, and every error names
//! the offending key or program id.

use kink_corpus::ProgramSource;
use kink_flow::manifest::{
    Budget, DEFAULT_MAX_DEPTH, DEFAULT_TIME_MS, Direction, FlowManifest, KrsSpec, ManifestError,
    ManifestFile, MaxRegression, MetricSection, Program, ProjectionKind, ProjectionSection,
    RecordCell, RejectedStage, Relation, SpecDecl, SpecSection,
};
use std::path::{Path, PathBuf};

fn decode(text: &str) -> Result<FlowManifest, ManifestError> {
    FlowManifest::decode(text, Path::new("corpus"))
}

fn error(text: &str) -> ManifestError {
    decode(text).expect_err("the manifest must be refused")
}

#[track_caller]
fn assert_error(text: &str, key: &str, message: &str) {
    let error = error(text);
    assert_eq!(error.key, key, "{error}");
    assert!(error.message.contains(message), "{error}");
    assert!(error.to_string().starts_with(key), "{error}");
}

const SPEC: &str = "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n";

#[test]
fn a_minimal_manifest_takes_every_default() {
    let manifest = decode(&format!("{SPEC}[[program]]\nid = \"one\"\ntext = \"1\"\n")).unwrap();
    assert_eq!(manifest.directory, PathBuf::from("corpus"));
    assert_eq!(manifest.spec.entry, "calc.k");
    assert_eq!(manifest.spec.main_module, "CALC");
    assert_eq!(manifest.spec.syntax_module, None);
    assert_eq!(manifest.spec.include_dirs, ["."]);
    assert_eq!(manifest.spec.md_selector, "k");
    assert_eq!(
        manifest.budget,
        Budget {
            memory_mb: None,
            resolve_memory_mb: None,
            time_ms: 10_000,
            max_depth: 100_000,
            work_factor: 5,
            baseline_max_work: None,
            baseline_max_polls: None,
            smt_resource_limit: kink_native::SMT_RESOURCE_LIMIT,
        }
    );
    assert_eq!(
        manifest.budget.backend_options(),
        kink_native::BACKEND_OPTIONS
    );
    assert_eq!((DEFAULT_TIME_MS, DEFAULT_MAX_DEPTH), (10_000, 100_000));
    assert_eq!(
        manifest.programs,
        [Program {
            id: "one".into(),
            source: Some(ProgramSource::Text("1".into())),
            start_sort: None,
            variables: vec![],
            inputs: toml::Table::new(),
            auxiliary: toml::Table::new(),
            case: None,
            case_file: None,
            expect: None,
            expect_for: Default::default(),
            provenance: None,
            rejected: None,
            stop_count: None,
            scope: Default::default(),
        }]
    );
    let empty = decode(SPEC).unwrap();
    assert!(empty.programs.is_empty());
    assert_eq!(
        decode(&format!("{SPEC}[budget]\n")).unwrap().budget,
        Budget::default()
    );
}

/// `[budget] resolve_memory_mb`, the declared peak of one mutation's resolution in MiB: absent
/// where undeclared (a resolution is then charged `memory_mb`), a positive integer where written,
/// and refused, naming the key, as zero, negative or not an integer.
#[test]
fn a_flow_declares_its_resolutions_peak_memory_in_mib() {
    assert_eq!(
        decode(&format!("{SPEC}[budget]\n"))
            .unwrap()
            .budget
            .resolve_memory_mb,
        None
    );
    assert_eq!(
        decode(&format!("{SPEC}[budget]\nresolve_memory_mb = 512\n"))
            .unwrap()
            .budget
            .resolve_memory_mb,
        Some(512)
    );
    for (keys, message) in [
        ("resolve_memory_mb = 0\n", "must be positive"),
        ("resolve_memory_mb = -4\n", "must be positive"),
        ("resolve_memory_mb = 2.5\n", "expected an integer"),
    ] {
        assert_error(
            &format!("{SPEC}[budget]\n{keys}"),
            "budget.resolve_memory_mb",
            message,
        );
    }
}

#[test]
fn every_key_decodes_to_its_value() {
    let manifest = decode(
        r#"
[spec]
entry = "src/../lang.md"
main_module = "LANG"
syntax_module = "LANG-SYNTAX"
include_dirs = ["include", "./lib"]
md_selector = "k | concrete"

[budget]
time_ms = 250
max_depth = 7
work_factor = 3
baseline_max_work = 20000
baseline_max_polls = 3000000
smt_resource_limit = 50000
resolve_memory_mb = 512

[[program]]
id = "from-file"
file = "programs/a.lang"
start_sort = "Stmt"
variables = { Z = "3", A = "true" }

[[program]]
id = "inline"
text = "1 + 2"
"#,
    )
    .unwrap();
    assert_eq!(manifest.spec.entry, "src/../lang.md");
    assert_eq!(manifest.spec.syntax_module.as_deref(), Some("LANG-SYNTAX"));
    assert_eq!(manifest.spec.include_dirs, ["include", "./lib"]);
    assert_eq!(manifest.spec.md_selector, "k | concrete");
    assert_eq!(
        manifest.budget,
        Budget {
            memory_mb: None,
            resolve_memory_mb: Some(512),
            time_ms: 250,
            max_depth: 7,
            work_factor: 3,
            baseline_max_work: Some(20_000),
            baseline_max_polls: Some(3_000_000),
            smt_resource_limit: std::num::NonZeroU32::new(50_000).unwrap(),
        }
    );
    // `smt_resource_limit` bounds the first attempt of every solver query of a run in Z3
    // resource units; the retries and the clock-free mode are kink's.
    assert_eq!(
        manifest.budget.backend_options(),
        kink_native::backend_options(std::num::NonZeroU32::new(50_000).unwrap())
    );
    assert_eq!(
        manifest.budget.backend_options().smt_retry_limit,
        kink_native::BACKEND_OPTIONS.smt_retry_limit
    );
    // FB45-KINK: `work_factor` calibrates the mutants' bound of polls from each program's
    // baseline polls, with the corpus's largest baseline as the floor; absent, it is 5.
    assert_eq!(
        manifest.budget.work(1_234),
        kink_campaign::WorkBudget::Calibrated {
            factor: 3,
            floor: 1_234
        }
    );
    assert_eq!(
        Budget::default().work(0),
        kink_campaign::WorkBudget::Calibrated {
            factor: kink_flow::manifest::DEFAULT_WORK_FACTOR,
            floor: 0
        }
    );
    assert_eq!(kink_flow::manifest::DEFAULT_WORK_FACTOR, 5);
    assert_eq!(
        manifest.programs,
        [
            Program {
                id: "from-file".into(),
                source: Some(ProgramSource::File("programs/a.lang".into())),
                start_sort: Some("Stmt".into()),
                variables: vec![("A".into(), "true".into()), ("Z".into(), "3".into())],
                inputs: toml::Table::new(),
                auxiliary: toml::Table::new(),
                case: None,
                case_file: None,
                expect: None,
                expect_for: Default::default(),
                provenance: None,
                rejected: None,
                stop_count: None,
                scope: Default::default(),
            },
            Program {
                id: "inline".into(),
                source: Some(ProgramSource::Text("1 + 2".into())),
                start_sort: None,
                variables: vec![],
                inputs: toml::Table::new(),
                auxiliary: toml::Table::new(),
                case: None,
                case_file: None,
                expect: None,
                expect_for: Default::default(),
                provenance: None,
                rejected: None,
                stop_count: None,
                scope: Default::default(),
            },
        ]
    );
}

#[test]
fn read_resolves_paths_against_the_manifests_directory() {
    let root = kink_patch::repo::kink_root().join("testdata/flow/calc");
    let manifest = FlowManifest::read(&root.join("FLOW.toml")).unwrap();
    assert_eq!(manifest.directory, root);
    assert_eq!(
        manifest
            .programs
            .iter()
            .map(|p| p.id.as_str())
            .collect::<Vec<_>>(),
        ["add", "nested", "sub", "inline"]
    );
    let missing = FlowManifest::read(&root.join("MISSING.toml")).unwrap_err();
    assert!(
        missing.message.contains("cannot read the manifest"),
        "{missing}"
    );
}

#[test]
fn unknown_keys_are_errors_naming_the_key() {
    assert_error(&format!("{SPEC}extra = 1\n"), "spec.extra", "unknown key");
    assert_error(&format!("bogus = 1\n{SPEC}"), "bogus", "unknown key");
    assert_error(
        "[spec]\nentyr = \"calc.k\"\nmain_module = \"CALC\"\n",
        "spec.entyr",
        "unknown key",
    );
    assert_error(
        &format!("{SPEC}[budget]\ntime = 5\n"),
        "budget.time",
        "unknown key",
    );
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"p\"\ntext = \"1\"\nstart = \"Exp\"\n"),
        "program \"p\".start",
        "unknown key",
    );
}

#[test]
fn program_ids_must_be_present_nonempty_and_unique() {
    assert_error(
        &format!(
            "{SPEC}[[program]]\nid = \"p\"\ntext = \"1\"\n[[program]]\nid = \"p\"\ntext = \"2\"\n"
        ),
        "program \"p\"",
        "duplicate program id",
    );
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"a\"\ntext = \"1\"\n[[program]]\ntext = \"2\"\n"),
        "program[1].id",
        "missing required key",
    );
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"\"\ntext = \"1\"\n"),
        "program[0].id",
        "must not be empty",
    );
    assert_error(
        &format!("program = 3\n{SPEC}"),
        "program",
        "expected [[program]] tables",
    );
}

#[test]
fn a_program_has_at_most_one_of_file_and_text() {
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"both\"\nfile = \"a\"\ntext = \"1\"\n"),
        "program \"both\"",
        "has both file and text",
    );
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"num\"\ntext = 1\n"),
        "program \"num\".text",
        "expected a string",
    );
}

/// A case of a definition without `$PGM` has no program text: it binds every configuration
/// variable by name. A start sort applies to a program text only, so it is refused without one.
#[test]
fn a_program_without_file_or_text_is_a_program_less_case() {
    let manifest = decode(&format!(
        "{SPEC}[[program]]\nid = \"bare\"\nvariables = {{ ENTRY = \"run\" }}\n"
    ))
    .unwrap();
    assert_eq!(
        manifest.programs,
        [Program {
            id: "bare".into(),
            source: None,
            start_sort: None,
            variables: vec![("ENTRY".into(), "run".into())],
            inputs: toml::Table::new(),
            auxiliary: toml::Table::new(),
            case: None,
            case_file: None,
            expect: None,
            expect_for: Default::default(),
            provenance: None,
            rejected: None,
            stop_count: None,
            scope: Default::default(),
        }]
    );
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"sorted\"\nstart_sort = \"Exp\"\n"),
        "program \"sorted\".start_sort",
        "start_sort applies to a program text; this program has none",
    );
}

/// `inputs` is kept as written, documents by input name, for a front end's decoder; kink-flow
/// does not read it. A value that is not a table is refused naming the key.
#[test]
fn typed_inputs_are_kept_as_written() {
    let manifest = decode(&format!(
        "{SPEC}[[program]]\nid = \"typed\"\n[program.inputs]\nrom = {{ \"$file\" = \"rom.bin\" }}\n\
         memory = {{ \"0x0100\" = 0, \"0x0101\" = 195 }}\n"
    ))
    .unwrap();
    let program = &manifest.programs[0];
    assert_eq!(program.source, None);
    assert_eq!(
        program.inputs.keys().collect::<Vec<_>>(),
        ["memory", "rom"],
        "{program:?}"
    );
    assert_eq!(
        program.inputs["rom"]["$file"].as_str(),
        Some("rom.bin"),
        "{program:?}"
    );
    assert_eq!(
        program.inputs["memory"]["0x0101"].as_integer(),
        Some(195),
        "{program:?}"
    );
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"v\"\ninputs = [\"rom\"]\n"),
        "program \"v\".inputs",
        "expected a table of typed inputs by name",
    );
    // A decoded manifest has no decoder: kink reads K text only.
    assert!(manifest.input_decoder.get().is_none());
}

/// A listed program may state that it must be rejected before it runs, `expect = { rejected =
/// "parse" | "input" }` (PJ-32), and in that form only: a table whose one key is `rejected`, the
/// string `parse` or `input`. It is read as `Program::rejected` and leaves `expect` (a case
/// document's expected end) empty; every other form is refused, naming the key.
#[test]
fn a_listed_program_may_state_that_it_is_rejected_before_it_runs() {
    let manifest = decode(&format!(
        "{SPEC}[[program]]\nid = \"bad\"\ntext = \"1 +\"\nexpect = {{ rejected = \"parse\" }}\n\
         [[program]]\nid = \"typed\"\ninputs = {{ n = \"one\" }}\n[program.expect]\nrejected = \"input\"\n\
         [[program]]\nid = \"plain\"\ntext = \"1\"\n"
    ))
    .unwrap();
    let stated = manifest
        .programs
        .iter()
        .map(|program| {
            (
                program.id.as_str(),
                program.rejected,
                program.expect.is_none(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        stated,
        [
            ("bad", Some(RejectedStage::Parse), true),
            ("typed", Some(RejectedStage::Input), true),
            ("plain", None, true),
        ]
    );
    let form = "a program entry's `expect` states only that the program is rejected";
    for (expect, key) in [
        ("expect = 1", "program \"p\".expect"),
        ("expect = {}", "program \"p\".expect"),
        ("expect = { halt = \"stuck\" }", "program \"p\".expect.halt"),
        (
            "expect = { rejected = \"parse\", halt = \"stuck\" }",
            "program \"p\".expect.halt",
        ),
        (
            "expect = { rejected = \"run\" }",
            "program \"p\".expect.rejected",
        ),
        (
            "expect = { rejected = true }",
            "program \"p\".expect.rejected",
        ),
    ] {
        assert_error(
            &format!("{SPEC}[[program]]\nid = \"p\"\ntext = \"1\"\n{expect}\n"),
            key,
            form,
        );
    }
    // The statement is in no program digest: a program that states it is one program to every
    // store with the same program that does not.
    let bare = decode(&format!(
        "{SPEC}[[program]]\nid = \"bad\"\ntext = \"1 +\"\n"
    ))
    .unwrap();
    let inputs = kink_flow::admit::CaseInputs::text("1 +");
    assert_eq!(
        kink_flow::digest::program_payload(&manifest.programs[0], &inputs),
        kink_flow::digest::program_payload(&bare.programs[0], &inputs)
    );
    assert_eq!(
        kink_flow::digest::program_digest(&manifest.programs[0], &inputs),
        kink_flow::digest::program_digest(&bare.programs[0], &inputs)
    );
}

#[test]
fn paths_that_leave_the_manifests_directory_are_errors() {
    for entry in ["../calc.k", "a/../../calc.k", "/abs/calc.k"] {
        assert_error(
            &format!("[spec]\nentry = {entry:?}\nmain_module = \"CALC\"\n"),
            "spec.entry",
            "leaves the manifest's directory",
        );
    }
    assert_error(
        "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\ninclude_dirs = [\".\", \"..\"]\n",
        "spec.include_dirs[1]",
        "leaves the manifest's directory",
    );
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"up\"\nfile = \"programs/../../x\"\n"),
        "program \"up\".file",
        "leaves the manifest's directory",
    );
    // Inside after normalisation: accepted.
    assert!(decode("[spec]\nentry = \"a/../calc.k\"\nmain_module = \"CALC\"\n").is_ok());
}

#[test]
fn required_keys_types_and_bounds_are_checked() {
    assert_error("", "spec", "missing required key");
    assert_error(
        "[spec]\nmain_module = \"CALC\"\n",
        "spec.entry",
        "missing required key",
    );
    assert_error(
        "[spec]\nentry = \"calc.k\"\n",
        "spec.main_module",
        "missing required key",
    );
    assert_error("spec = 1\n", "spec", "expected a table");
    assert_error(
        "[spec]\nentry = 1\nmain_module = \"CALC\"\n",
        "spec.entry",
        "expected a string",
    );
    assert_error(
        &format!("{SPEC}include_dirs = \"src\"\n"),
        "spec.include_dirs",
        "expected an array of strings",
    );
    assert_error(
        &format!("{SPEC}syntax_module = \"\"\n"),
        "spec.syntax_module",
        "must not be empty",
    );
    assert_error(
        &format!("{SPEC}[budget]\nmax_depth = 0\n"),
        "budget.max_depth",
        "must be positive",
    );
    assert_error(
        &format!("{SPEC}[budget]\ntime_ms = -5\n"),
        "budget.time_ms",
        "must be positive",
    );
    assert_error(
        &format!("{SPEC}[budget]\ntime_ms = \"10\"\n"),
        "budget.time_ms",
        "expected an integer",
    );
    assert_error(
        &format!("{SPEC}[budget]\nwork_factor = 0\n"),
        "budget.work_factor",
        "must be positive",
    );
    assert_error(
        &format!("{SPEC}[budget]\nwork_factor = 1.5\n"),
        "budget.work_factor",
        "expected an integer",
    );
    assert_error(
        &format!("{SPEC}[budget]\nbaseline_max_work = 0\n"),
        "budget.baseline_max_work",
        "must be positive",
    );
    assert_error(
        &format!("{SPEC}[budget]\nbaseline_max_polls = 0\n"),
        "budget.baseline_max_polls",
        "must be positive",
    );
    assert_error(
        &format!("{SPEC}[budget]\nbaseline_max_polls = 1.5\n"),
        "budget.baseline_max_polls",
        "expected an integer",
    );
    assert_error(
        &format!("{SPEC}[budget]\nbaseline_max_polls = \"100\"\n"),
        "budget.baseline_max_polls",
        "expected an integer",
    );
    assert_error(
        &format!("{SPEC}[budget]\nsmt_resource_limit = 0\n"),
        "budget.smt_resource_limit",
        "must be positive",
    );
    for units in ["536870912", "4294967296"] {
        assert_error(
            &format!("{SPEC}[budget]\nsmt_resource_limit = {units}\n"),
            "budget.smt_resource_limit",
            "must be at most 536870911, so that each of the 3 retries doubles it within 4294967295",
        );
    }
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"v\"\ntext = \"1\"\nvariables = {{ N = 42 }}\n"),
        "program \"v\".variables.N",
        "expected a string",
    );
    assert_error(
        &format!("{SPEC}[[program]]\nid = \"v\"\ntext = \"1\"\nvariables = [\"N\"]\n"),
        "program \"v\".variables",
        "expected a table of strings",
    );
    let syntax = error("[spec\nentry = \"calc.k\"\n");
    assert_eq!(syntax.key, "");
    assert!(syntax.message.starts_with("invalid TOML"), "{syntax}");
}

/// Two channels of `[observe]`, for the projections that name channels.
const OBSERVE: &str = "[[observe.point]]\nname = \"ticks\"\nbefore = [\"CALC.tick\"]\nstutter = \
                       \"count\"\ncells = [\"n\"]\n\n[[observe.log]]\nname = \"writes\"\ncell = \
                       \"bus\"\nat = [\"ticks\"]\n\n";

#[test]
fn a_flow_without_projections_has_the_default_one() {
    let manifest = decode(SPEC).unwrap();
    assert!(manifest.projections.is_empty());
    assert_eq!(manifest.record_cells, None);
    let default = ProjectionSection {
        name: "default".into(),
        kind: ProjectionKind::End,
        compare: None,
        front_end: serde_json::Map::new(),
        channels: None,
        domain: None,
        relation: Relation::Definition,
        metric: None,
        run: true,
    };
    assert_eq!(manifest.projections(), vec![default.clone()]);
    assert_eq!(manifest.projection("default"), Some(default.clone()));
    // The default compares every channel of `[observe]` besides every observable cell.
    let observed = decode(&format!("{SPEC}{OBSERVE}")).unwrap();
    assert_eq!(
        observed.projections(),
        vec![ProjectionSection {
            channels: Some(vec!["ticks".into(), "writes".into()]),
            ..default
        }]
    );
    assert_eq!(observed.record_cells, None);
}

#[test]
fn projections_decode_as_written_and_the_record_keeps_their_cells() {
    let manifest = decode(&format!(
        "{SPEC}{OBSERVE}[[projection]]\nname = \"regs\"\ncompare = [\"regs\", \"pc\"]\n\n\
         [[projection]]\nname = \"bus\"\nkind = \"end\"\ncompare = [\"bus\", \"pc\"]\nviews = \
         {{ bus = \"WritesView\" }}\nobserver = \"p:views\"\nchannels = [\"writes\"]\ndomain = \
         [\"cases/io/**\"]\n\n[[projection]]\nname = \"t\"\nkind = \"trace\"\nchannels = \
         [\"ticks\"]\n\n[[program]]\nid = \"cases/io/one\"\ntext = \"1\"\n"
    ))
    .unwrap();
    let names = manifest
        .projections
        .iter()
        .map(|projection| projection.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["regs", "bus", "t"]);
    // No implicit default beside declared projections.
    assert_eq!(manifest.projections(), manifest.projections);
    assert_eq!(manifest.projection("default"), None);
    let bus = manifest.projection("bus").unwrap();
    assert_eq!(bus.kind, ProjectionKind::End);
    assert_eq!(
        bus.value(),
        serde_json::json!({
            "name": "bus", "kind": "end", "compare": ["bus", "pc"],
            "views": {"bus": "WritesView"}, "observer": "p:views",
            "channels": ["writes"], "domain": ["cases/io/**"],
        })
    );
    let trace = manifest.projection("t").unwrap();
    assert_eq!(trace.kind, ProjectionKind::Trace);
    assert_eq!(trace.compare, None);
    assert_eq!(trace.channels, Some(vec!["ticks".into()]));
    // The union of the cells the projections compare, each once with the first projection that
    // names it; a trace projection keeps none.
    let kept = |cell: &str, projection: &str| RecordCell {
        cell: cell.into(),
        projection: projection.into(),
    };
    assert_eq!(
        manifest.record_cells,
        Some(vec![
            kept("regs", "regs"),
            kept("pc", "regs"),
            kept("bus", "bus")
        ])
    );
    assert_eq!(
        manifest.record_cell_names(),
        Some(vec!["regs".into(), "pc".into(), "bus".into()])
    );
}

/// Every document names the declared projections (`projections`), each its keys as written, and
/// one with `views` or `observer` its `observation`, the identity the front end stated for those
/// functions (null without one); a flow without `[[projection]]` names none, its `default` being
/// what `result` and `observe` already name.
#[test]
fn documents_name_the_declared_projections_with_each_observation() {
    assert_eq!(decode(SPEC).unwrap().projections_value(), None);
    assert_eq!(
        decode(&format!("{SPEC}{OBSERVE}"))
            .unwrap()
            .projections_value(),
        None
    );
    let manifest = decode(&format!(
        "{SPEC}{OBSERVE}[[projection]]\nname = \"regs\"\ncompare = [\"regs\", \"pc\"]\n\n\
         [[projection]]\nname = \"bus\"\ncompare = [\"bus\"]\nviews = {{ bus = \"WritesView\" \
         }}\nobserver = \"p:views\"\n\n[[projection]]\nname = \"t\"\nkind = \"trace\"\nchannels \
         = [\"ticks\"]\n"
    ))
    .unwrap();
    let bus = serde_json::json!({
        "name": "bus", "kind": "end", "compare": ["bus"],
        "views": {"bus": "WritesView"}, "observer": "p:views",
    });
    let named = |bus_observation: serde_json::Value| {
        let mut bus = bus.clone();
        bus["observation"] = bus_observation;
        serde_json::json!([
            {"name": "regs", "kind": "end", "compare": ["regs", "pc"]},
            bus,
            {"name": "t", "kind": "trace", "channels": ["ticks"]},
        ])
    };
    // No front end stated the identity of `bus`'s functions: the document says so.
    assert_eq!(
        manifest.projections_value(),
        Some(named(serde_json::Value::Null))
    );
    // A front end that resolved them states it; a projection that names no function has none.
    let identity = serde_json::json!({
        "observer": {"definition": "p:views", "definition_ir": "ab12"},
        "views": {"bus": "WritesView"},
    });
    let resolved = manifest
        .clone()
        .with_projection_observation("bus", identity.clone());
    assert_eq!(resolved.projections_value(), Some(named(identity)));
    let other = manifest.with_projection_observation(
        "bus",
        serde_json::json!({"observer": {"definition": "p:views", "definition_ir": "cd34"}}),
    );
    assert_ne!(other.projections_value(), resolved.projections_value());
}

#[test]
fn a_projection_that_compares_every_cell_keeps_every_cell_in_the_record() {
    for every in [
        "[[projection]]\nname = \"all\"\n",
        "[[projection]]\nname = \"all\"\nviews = { bus = \"WritesView\" }\n",
        "[[projection]]\nname = \"a\"\nkind = \"accepts\"\n",
    ] {
        let manifest = decode(&format!(
            "{SPEC}[[projection]]\nname = \"regs\"\ncompare = [\"regs\"]\n\n{every}"
        ))
        .unwrap();
        assert_eq!(manifest.record_cells, None, "{every}");
    }
    // Every projection a trace projection: the record keeps no cell of the end.
    let traces = decode(&format!(
        "{SPEC}{OBSERVE}[[projection]]\nname = \"t\"\nkind = \"trace\"\nchannels = [\"ticks\"]\n"
    ))
    .unwrap();
    assert_eq!(traces.record_cells, Some(Vec::new()));
}

/// A snapshot projection (projections PJ-20) reads no side of the definition, so it keeps no cell
/// of the result record, whatever its kind (PJ-11, U11f): a flow whose every projection is a
/// snapshot keeps none, as one of trace projections does, and beside definition projections the
/// record is their union.
#[test]
fn a_snapshot_projection_keeps_no_cell_in_the_record() {
    let snapshots = "[[projection]]\nname = \"msg\"\nkind = \"accepts\"\nrelation = \"snapshot\"\n\n\
                     [[projection]]\nname = \"end\"\nrelation = \"snapshot\"\n\n";
    let only = decode(&format!("{SPEC}{snapshots}")).unwrap();
    assert_eq!(only.record_cells, Some(Vec::new()));
    let narrowed = decode(&format!(
        "{SPEC}{snapshots}[[projection]]\nname = \"regs\"\ncompare = [\"k\"]\n"
    ))
    .unwrap();
    assert_eq!(
        narrowed.record_cells,
        Some(vec![RecordCell {
            cell: "k".into(),
            projection: "regs".into(),
        }])
    );
    // A definition projection that keeps every cell keeps them still.
    let every = decode(&format!(
        "{SPEC}{snapshots}[[projection]]\nname = \"acc\"\nkind = \"accepts\"\n"
    ))
    .unwrap();
    assert_eq!(every.record_cells, None);
}

/// `[run] projections` lists the projections `run` judges under, in its order; without it, every
/// projection the flow has but its snapshot projections (`default` alone for a flow that declares
/// none).
#[test]
fn run_lists_the_projections_it_judges_under() {
    let names = |manifest: &FlowManifest| {
        manifest
            .run_projections()
            .into_iter()
            .map(|projection| projection.name)
            .collect::<Vec<_>>()
    };
    assert_eq!(names(&decode(SPEC).unwrap()), ["default"]);
    let two = "[[projection]]\nname = \"a\"\ncompare = [\"k\"]\n\n\
               [[projection]]\nname = \"b\"\n\n";
    let declared = decode(&format!("{SPEC}{two}")).unwrap();
    assert_eq!(declared.run_projections, None);
    assert_eq!(names(&declared), ["a", "b"]);
    let listed = decode(&format!("{SPEC}{two}[run]\nprojections = [\"b\", \"a\"]\n")).unwrap();
    assert_eq!(names(&listed), ["b", "a"]);
    // A flow without projections may name its one projection.
    let default = decode(&format!("{SPEC}[run]\nprojections = [\"default\"]\n")).unwrap();
    assert_eq!(names(&default), ["default"]);
    for (text, key, message) in [
        (
            "[run]\nprojections = [\"c\"]\n",
            "run.projections[0]",
            "`c` is no projection of the flow (it has `a`, `b`)",
        ),
        (
            "[run]\nprojections = [\"a\", \"a\"]\n",
            "run.projections",
            "names `a` twice",
        ),
        (
            "[run]\nprojections = []\n",
            "run.projections",
            "names no projection",
        ),
        ("[run]\nslots = 1\n", "run.slots", "unknown key"),
    ] {
        assert_error(&format!("{SPEC}{two}{text}"), key, message);
    }
    assert_error(
        &format!("{SPEC}[run]\nprojections = [\"a\"]\n"),
        "run.projections[0]",
        "`a` is no projection of the flow (it has `default`)",
    );
    // A snapshot projection is `compare`'s alone: left out of the default, refused when named.
    let snapshot = "[[projection]]\nname = \"msg\"\nkind = \"accepts\"\nrelation = \"snapshot\"\n\n\
                    [[projection]]\nname = \"acc\"\nkind = \"accepts\"\n\n";
    let snapshots = decode(&format!("{SPEC}{snapshot}")).unwrap();
    assert_eq!(names(&snapshots), ["acc"]);
    assert_error(
        &format!("{SPEC}{snapshot}[run]\nprojections = [\"acc\", \"msg\"]\n"),
        "run.projections[1]",
        "`msg` is a snapshot projection",
    );
    let only = decode(&format!(
        "{SPEC}[[projection]]\nname = \"msg\"\nkind = \"accepts\"\nrelation = \"snapshot\"\n"
    ))
    .unwrap();
    assert_eq!(names(&only), Vec::<String>::new());
}

#[test]
fn projection_run_false_excludes_from_run_while_keeping_record_cells_and_compare() {
    let text = format!(
        "{SPEC}[[projection]]\nname = \"primary\"\ncompare = [\"k\"]\n\n\
         [[projection]]\nname = \"compare_only\"\ncompare = [\"out\"]\nrun = false\n\n"
    );
    let manifest = decode(&text).unwrap();
    assert_eq!(
        manifest
            .projections()
            .iter()
            .map(|p| p.name.as_str())
            .collect::<Vec<_>>(),
        ["primary", "compare_only"]
    );
    assert_eq!(
        manifest
            .run_projections()
            .iter()
            .map(|p| p.name.as_str())
            .collect::<Vec<_>>(),
        ["primary"]
    );
    // Baseline record cells still keep `out` so `compare` works without cache invalidation.
    assert_eq!(
        manifest.record_cell_names().as_deref(),
        Some(&["k".to_owned(), "out".to_owned()][..])
    );
    // Default `run = true` omits `"run"` in JSON; `run = false` emits `"run": false`.
    assert!(manifest.projections[0].value().get("run").is_none());
    assert_eq!(
        manifest.projections[1].value().get("run"),
        Some(&serde_json::json!(false))
    );
    // Explicit `[run] projections` naming a `run = false` projection is refused.
    assert_error(
        &format!("{text}[run]\nprojections = [\"primary\", \"compare_only\"]\n"),
        "run.projections[1]",
        "`compare_only` has `run = false`",
    );
    // Non-boolean `run` and `run` on compare-only kinds are refused.
    assert_error(
        &format!("{SPEC}[[projection]]\nname = \"p\"\nrun = \"no\"\n"),
        "projection[0].run",
        "expected a boolean",
    );
    assert_error(
        &format!(
            "{SPEC}[[projection]]\nname = \"snap\"\nkind = \"accepts\"\n\
             relation = \"snapshot\"\nrun = false\n"
        ),
        "projection[0].run",
        "judged by `compare` only",
    );
    assert_error(
        &format!(
            "{SPEC}[[projection]]\nname = \"peer\"\nkind = \"accepts\"\n\
             relation = \"peers\"\nrun = true\n"
        ),
        "projection[0].run",
        "judged by `compare` only",
    );
    assert_error(
        &format!(
            "{SPEC}[[projection]]\nname = \"m\"\nkind = \"metric\"\n\
             metric = \"bytes\"\ndirection = \"lower\"\nrun = false\n"
        ),
        "projection[0].run",
        "judged by `compare` only",
    );
}

/// `[run] determinacy` gives every pair a determinacy slot (README "Determinacy kills"): `false`
/// without the key or the table, a boolean only, and on its own it leaves the projections `run`
/// judges under as without it.
#[test]
fn run_determinacy_is_a_boolean_and_leaves_the_projections_as_they_are() {
    let without = decode(SPEC).unwrap();
    assert!(!without.run_determinacy);
    let only = decode(&format!("{SPEC}[run]\ndeterminacy = true\n")).unwrap();
    assert!(only.run_determinacy);
    assert_eq!(only.run_projections, None);
    assert_eq!(only.run_projections(), without.run_projections());
    let off = decode(&format!("{SPEC}[run]\ndeterminacy = false\n")).unwrap();
    assert!(!off.run_determinacy);
    let both = decode(&format!(
        "{SPEC}[run]\nprojections = [\"default\"]\ndeterminacy = true\n"
    ))
    .unwrap();
    assert!(both.run_determinacy);
    assert_eq!(both.run_projections, Some(vec!["default".to_owned()]));
    assert_error(
        &format!("{SPEC}[run]\ndeterminacy = \"yes\"\n"),
        "run.determinacy",
        "expected a boolean",
    );
}

/// `[run] executed_cells_only` (README "Kills under each projection"): `false` without the key, a
/// boolean only, beside the other `[run]` keys.
#[test]
fn run_executed_cells_only_is_a_boolean() {
    assert!(!decode(SPEC).unwrap().run_executed_cells_only);
    let on = decode(&format!(
        "{SPEC}[run]\ndeterminacy = true\nexecuted_cells_only = true\n"
    ))
    .unwrap();
    assert!(on.run_executed_cells_only);
    assert!(on.run_determinacy);
    assert!(
        !decode(&format!("{SPEC}[run]\nexecuted_cells_only = false\n"))
            .unwrap()
            .run_executed_cells_only
    );
    assert_error(
        &format!("{SPEC}[run]\nexecuted_cells_only = 1\n"),
        "run.executed_cells_only",
        "expected a boolean",
    );
}

#[test]
fn projection_errors_name_the_key() {
    let p = "[[projection]]\nname = \"p\"\n";
    for (text, key, message) in [
        (
            "[[projection]]\ncompare = [\"k\"]\n",
            "projection[0].name",
            "missing",
        ),
        (
            "[[projection]]\nname = \" \"\n",
            "projection[0].name",
            "is blank",
        ),
        (
            "[[projection]]\nname = \"p\"\n\n[[projection]]\nname = \"p\"\n",
            "projection[1].name",
            "`p` is declared twice (projection[0] declares it first)",
        ),
        (
            "[[projection]]\nname = \"p\"\nkind = \"metric\"\n",
            "projection[0].metric",
            "missing",
        ),
        (
            "[[projection]]\nname = \"p\"\nkind = \"view\"\n",
            "projection[0].kind",
            "`view` is no kind: `end` (the default), `accepts`, `trace` or `metric`",
        ),
        (
            "[[projection]]\nname = \"p\"\nkind = 1\n",
            "projection[0].kind",
            "expected a string",
        ),
        (
            "[[projection]]\nname = \"p\"\ncompare = []\n",
            "projection[0].compare",
            "names no cell",
        ),
        (
            "[[projection]]\nname = \"p\"\ncompare = [\"k\", \"k\"]\n",
            "projection[0].compare",
            "names `k` twice",
        ),
        (
            "[[projection]]\nname = \"p\"\ncompare = \"k\"\n",
            "projection[0].compare",
            "expected an array of cell names",
        ),
        (
            "[[projection]]\nname = \"p\"\nviews = { bus = 1 }\n",
            "projection[0].views",
            "expected a table of nonempty strings",
        ),
        (
            "[[projection]]\nname = \"p\"\nkind = \"accepts\"\ncompare = [\"k\"]\n",
            "projection[0].compare",
            "an `accepts` projection",
        ),
        (
            "[[projection]]\nname = \"p\"\nkind = \"trace\"\ncompare = [\"k\"]\n",
            "projection[0].compare",
            "a `trace` projection",
        ),
        (
            "[[projection]]\nname = \"p\"\nkind = \"trace\"\n",
            "projection[0].channels",
            "a `trace` projection compares the channels",
        ),
        (
            "[[projection]]\nname = \"p\"\nchannels = [\"ticks\"]\n",
            "projection[0].channels",
            "the flow declares none",
        ),
        (
            "[[projection]]\nname = \"p\"\nslots = 2\n",
            "projection[0].slots",
            "unknown key",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = []\n",
            "projection[0].domain",
            "names no case",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = \"x\"\n",
            "projection[0].domain",
            "expected an array of case patterns",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = [\"/abs\"]\n",
            "projection[0].domain[0]",
            "is absolute",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = [\"one\", \"cases/*\"]\n\n\
             [[program]]\nid = \"one\"\ntext = \"1\"\n",
            "projection[0].domain[1]",
            "matches no program of the flow",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = {}\n",
            "projection[0].domain",
            "names neither include, exclude, hits nor excludes_hit",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { hits = [] }\n",
            "projection[0].domain.hits",
            "names no pattern",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { excludes_hit = \"x\" }\n",
            "projection[0].domain.excludes_hit",
            "expected an array of pattern ids",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { hits = [\"a\", \"a\"] }\n",
            "projection[0].domain.hits",
            "names `a` twice",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { include = [] }\n",
            "projection[0].domain.include",
            "names no case",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { exclude = [] }\n",
            "projection[0].domain.exclude",
            "names no case",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { exclude = \"x\" }\n",
            "projection[0].domain.exclude",
            "expected an array of case patterns",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { exclude = [\"a//b\"] }\n",
            "projection[0].domain.exclude[0]",
            "empty component",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { only = [\"x\"] }\n",
            "projection[0].domain.only",
            "unknown key",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { include = [\"one\", \"cases/*\"] }\n\n\
             [[program]]\nid = \"one\"\ntext = \"1\"\n",
            "projection[0].domain.include[1]",
            "matches no program of the flow",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { include = [\"one\"], exclude = \
             [\"two\"] }\n\n[[program]]\nid = \"one\"\ntext = \"1\"\n\n[[program]]\nid = \
             \"two\"\ntext = \"2\"\n",
            "projection[0].domain.exclude[0]",
            "removes nothing",
        ),
        (
            "[[projection]]\nname = \"p\"\ndomain = { exclude = [\"one\"] }\n\n\
             [[program]]\nid = \"one\"\ntext = \"1\"\n",
            "projection[0].domain.exclude",
            "removes every program",
        ),
    ] {
        assert_error(&format!("{SPEC}{text}"), key, message);
    }
    assert_error(
        &format!("projection = 1\n{SPEC}"),
        "projection",
        "expected [[projection]] tables",
    );
    assert_error(
        &format!("{SPEC}{OBSERVE}{p}channels = [\"ticks\", \"tocks\"]\n"),
        "projection[0].channels[1]",
        "`tocks` is no channel of [observe] (its channels: `ticks`, `writes`)",
    );
    assert_error(
        &format!("{SPEC}{OBSERVE}{p}kind = \"trace\"\nchannels = []\n"),
        "projection[0].channels",
        "names no channel",
    );
}

/// A projection's `domain` written as a table `{ include, exclude }` holds what some include
/// pattern holds (every case without `include`) and no exclude pattern holds; documents name it
/// as written, and a domain written as an array is named as before.
#[test]
fn a_domain_table_is_decoded_and_named_as_written() {
    let manifest = decode(&format!(
        "{SPEC}[[projection]]\nname = \"most\"\ndomain = {{ include = [\"cases/*\"], exclude = \
         [\"cases/slow\"] }}\n\n[[projection]]\nname = \"rest\"\ndomain = {{ exclude = \
         [\"cases/*\"] }}\n\n[[projection]]\nname = \"listed\"\ndomain = [\"cases/*\"]\n\n\
         [[projection]]\nname = \"hit\"\ndomain = {{ include = [\"cases/*\"], hits = [\"a\"], \
         excludes_hit = [\"b\", \"c\"] }}\n\n\
         [[program]]\nid = \"cases/fast\"\ntext = \"1\"\n\n[[program]]\nid = \"cases/slow\"\n\
         text = \"2\"\n\n[[program]]\nid = \"sum\"\ntext = \"3\"\n"
    ))
    .unwrap();
    let held = |name: &str| {
        let projection = manifest.projection(name).unwrap();
        manifest
            .programs
            .iter()
            .filter(|program| projection.holds(program))
            .map(|program| program.id.as_str())
            .collect::<Vec<_>>()
    };
    assert_eq!(held("most"), ["cases/fast"]);
    // A domain that names patterns holds no program until a command resolves it
    // (`kink_flow::domain`): the glob part alone decides who is outside.
    let behavioral = manifest.projection("hit").unwrap();
    assert!(behavioral.is_behavioral());
    let membership = |id: &str| {
        let program = manifest.programs.iter().find(|p| p.id == id).unwrap();
        behavioral.membership(program)
    };
    assert!(membership("cases/fast").is_undecided());
    assert_eq!(membership("sum"), kink_flow::Membership::Outside);
    assert_eq!(held("hit"), Vec::<&str>::new());
    assert_eq!(held("rest"), ["sum"]);
    assert_eq!(held("listed"), ["cases/fast", "cases/slow"]);
    let domains = manifest
        .projections_value()
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|projection| projection["domain"].clone())
        .collect::<Vec<_>>();
    assert_eq!(
        domains,
        [
            serde_json::json!({"include": ["cases/*"], "exclude": ["cases/slow"]}),
            serde_json::json!({"exclude": ["cases/*"]}),
            serde_json::json!(["cases/*"]),
            serde_json::json!({"include": ["cases/*"], "hits": ["a"], "excludes_hit": ["b", "c"]}),
        ]
    );
}

/// `relation = "snapshot"` (projections PJ-20) on an `accepts` projection, or on an `end`
/// projection that observes the end as stated; documents name it, and a projection without it
/// is named as before. A trace projection, or an end projection that narrows or views its cells,
/// has no snapshot, and one snapshot projection is named by one implementation.
#[test]
fn a_snapshot_projection_is_decoded_and_named() {
    let manifest = decode(&format!(
        "{SPEC}[[projection]]\nname = \"msg\"\nkind = \"accepts\"\nrelation = \"snapshot\"\n\n\
         [[projection]]\nname = \"end\"\nrelation = \"snapshot\"\n\n[[projection]]\nname = \
         \"acc\"\nkind = \"accepts\"\n\n[[implementation]]\nname = \"cli\"\ngiven = \
         \"inputs\"\ncommand = [\"cli\"]\nviews = [{{ projection = \"msg\" }}, \
         {{ projection = \"end\" }}, {{ projection = \"acc\" }}]\n"
    ))
    .unwrap();
    let relations = manifest
        .projections
        .iter()
        .map(|projection| (projection.name.as_str(), projection.relation))
        .collect::<Vec<_>>();
    assert_eq!(
        relations,
        [
            ("msg", Relation::Snapshot),
            ("end", Relation::Snapshot),
            ("acc", Relation::Definition)
        ]
    );
    let named = manifest.projections_value().unwrap();
    assert_eq!(named[0]["relation"], "snapshot");
    assert_eq!(named[1]["relation"], "snapshot");
    assert!(named[2].get("relation").is_none(), "{named}");
    // A snapshot projection keeps no cell; `acc`, an `accepts` projection of the definition,
    // keeps every cell.
    assert_eq!(manifest.record_cells, None);
    let p = "[[projection]]\nname = \"p\"\n";
    for (text, key, message) in [
        (
            format!("{p}relation = \"equal\"\n"),
            "projection[0].relation",
            "`equal` is no relation: `snapshot`",
        ),
        (
            format!("{p}relation = 1\n"),
            "projection[0].relation",
            "expected a string",
        ),
        (
            format!("{p}compare = [\"k\"]\nrelation = \"snapshot\"\n"),
            "projection[0].compare",
            "a snapshot of an end holds the end as the implementation's answer states it",
        ),
        (
            format!("{p}views = {{ k = \"V\" }}\nrelation = \"snapshot\"\n"),
            "projection[0].views",
            "a snapshot of an end holds the end",
        ),
        (
            format!(
                "{p}relation = \"snapshot\"\n\n[[implementation]]\nname = \"a\"\ngiven = \
                 \"inputs\"\ncommand = [\"a\"]\nviews = [{{ projection = \"p\" }}]\n\n[[implementation]]\nname = \
                 \"b\"\ngiven = \"inputs\"\ncommand = [\"b\"]\nviews = [{{ projection = \"p\" }}]\n"
            ),
            "implementation[1].views[0].projection",
            "the projection `p` is a snapshot, and implementation[0] names it first",
        ),
    ] {
        assert_error(&format!("{SPEC}{text}"), key, message);
    }
    assert_error(
        &format!(
            "{SPEC}{OBSERVE}{p}kind = \"trace\"\nchannels = [\"ticks\"]\nrelation = \"snapshot\"\n"
        ),
        "projection[0].relation",
        "a `trace` projection has no snapshot",
    );
}

/// A `metric` projection names one metric of an implementation's answer and the direction that is
/// better (projections PJ-21): a deterministic one is a snapshot of its baseline, gated where it
/// has `max_regression`; a host-dependent one is reported only. It keeps no cell of the record.
#[test]
fn a_metric_projection_is_decoded_and_named() {
    let implementation = |views: &str| {
        format!(
            "[[implementation]]\nname = \"cli\"\ngiven = \"inputs\"\ncommand = [\"cli\"]\nviews = [{views}]\n"
        )
    };
    let manifest = decode(&format!(
        "{SPEC}[[projection]]\nname = \"alloc\"\nkind = \"metric\"\nmetric = \"bytes\"\n\
         direction = \"lower\"\nmax_regression = {{ percent = 5 }}\n\n[[projection]]\nname = \
         \"steps\"\nkind = \"metric\"\nmetric = \"steps\"\ndirection = \"higher\"\nrelation = \
         \"snapshot\"\n\n[[projection]]\nname = \"wall\"\nkind = \"metric\"\nmetric = \"wall_ns\"\n\
         direction = \"lower\"\nhost_dependent = true\n\n{}",
        implementation(
            "{ projection = \"alloc\", required = true }, { projection = \"steps\" }, { projection \
             = \"wall\" }"
        )
    ))
    .unwrap();
    let alloc = manifest.projection("alloc").unwrap();
    assert_eq!(alloc.kind, ProjectionKind::Metric);
    assert_eq!(
        alloc.metric,
        Some(MetricSection {
            name: "bytes".into(),
            direction: Direction::Lower,
            max_regression: Some(MaxRegression::Percent(5)),
            host_dependent: false,
            source: kink_flow::MetricSource::Implementation,
        })
    );
    assert_eq!(alloc.relation, Relation::Snapshot);
    let steps = manifest.projection("steps").unwrap();
    assert_eq!(steps.relation, Relation::Snapshot);
    let wall = manifest.projection("wall").unwrap();
    assert_eq!(wall.relation, Relation::Reported);
    assert!(wall.is_host_dependent() && !wall.is_snapshot());
    // A metric view compares no cell and no channel, and keeps no cell of the record.
    let views = &manifest.implementations[0].views;
    assert!(
        views
            .iter()
            .all(|view| !view.accepts && view.channels.is_none())
    );
    assert!(views[0].required && views[0].front_end.is_empty());
    assert_eq!(manifest.record_cells, Some(Vec::new()));
    // `run` judges no metric projection: none is listed by default, and naming one is refused.
    assert_eq!(manifest.run_projections(), Vec::new());
    assert_error(
        &format!(
            "{SPEC}[run]\nprojections = [\"steps\"]\n\n[[projection]]\nname = \"steps\"\nkind = \
             \"metric\"\nmetric = \"s\"\ndirection = \"lower\"\n"
        ),
        "run.projections[0]",
        "`steps` is a metric projection",
    );
    // A mutation's `expect` naming one could never be checked, so a list stating it is refused
    // (FX1, review run-projection 4): a deterministic metric is a snapshot by its relation, and
    // a host-dependent one is refused as a metric projection.
    for (name, refusal) in [
        ("steps", "`steps` is a snapshot projection"),
        ("wall", "`wall` is a metric projection"),
    ] {
        let list = kink_flow::MutationList::decode(&format!(
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"m\"\nexpect = {{ {name} = \"kill\" }}\n\n  \
             [[mutation.edit]]\n  rule = \"r\"\n  find = \"a\"\n  replace = \"b\"\n"
        ))
        .unwrap();
        let error = list.check_projections(&manifest).unwrap_err();
        assert_eq!(error.key, format!("mutation \"m\".expect.{name}"));
        assert!(error.message.contains(refusal), "{error:?}");
    }
    let named = manifest.projections_value().unwrap();
    assert_eq!(
        named[0],
        serde_json::json!({"name": "alloc", "kind": "metric", "metric": "bytes", "direction":
            "lower", "max_regression": {"percent": 5}, "relation": "snapshot"})
    );
    assert_eq!(named[1]["relation"], "snapshot");
    assert_eq!(
        named[2],
        serde_json::json!({"name": "wall", "kind": "metric", "metric": "wall_ns", "direction":
            "lower", "host_dependent": true})
    );
    // A host-dependent metric's projection may be named by several implementations: it has no
    // snapshot.
    decode(&format!(
        "{SPEC}[[projection]]\nname = \"wall\"\nkind = \"metric\"\nmetric = \"w\"\ndirection = \
         \"lower\"\nhost_dependent = true\n\n{}\n[[implementation]]\nname = \"other\"\ngiven = \
         \"inputs\"\ncommand = [\"o\"]\nviews = [{{ projection = \"wall\" }}]\n",
        implementation("{ projection = \"wall\" }")
    ))
    .unwrap();
    let m = "[[projection]]\nname = \"m\"\nkind = \"metric\"\n";
    let gated = format!("{m}metric = \"b\"\ndirection = \"lower\"\n");
    for (text, key, message) in [
        (
            format!("{m}direction = \"lower\"\n"),
            "projection[0].metric",
            "missing",
        ),
        (
            format!("{m}metric = \" \"\ndirection = \"lower\"\n"),
            "projection[0].metric",
            "is blank",
        ),
        (
            format!("{m}metric = \"b\"\n"),
            "projection[0].direction",
            "missing",
        ),
        (
            format!("{m}metric = \"b\"\ndirection = \"down\"\n"),
            "projection[0].direction",
            "`down` is no direction: `lower`",
        ),
        (
            format!("{gated}max_regression = 5\n"),
            "projection[0].max_regression",
            "expected `{ absolute = N }`",
        ),
        (
            format!("{gated}max_regression = {{ absolute = 1, percent = 2 }}\n"),
            "projection[0].max_regression",
            "expected `{ absolute = N }`",
        ),
        (
            format!("{gated}max_regression = {{ relative = 2 }}\n"),
            "projection[0].max_regression.relative",
            "expected `{ absolute = N }`",
        ),
        (
            format!("{gated}max_regression = {{ percent = -1 }}\n"),
            "projection[0].max_regression.percent",
            "must not be negative",
        ),
        (
            format!("{gated}max_regression = {{ percent = 0.5 }}\n"),
            "projection[0].max_regression.percent",
            "expected an integer",
        ),
        (
            format!("{gated}host_dependent = \"yes\"\n"),
            "projection[0].host_dependent",
            "expected a boolean",
        ),
        (
            format!("{gated}host_dependent = true\nmax_regression = {{ absolute = 1 }}\n"),
            "projection[0].max_regression",
            "a host-dependent metric is reported only",
        ),
        (
            format!("{gated}host_dependent = true\nrelation = \"snapshot\"\n"),
            "projection[0].relation",
            "a host-dependent metric is reported only",
        ),
        (
            format!("{gated}relation = \"equal\"\n"),
            "projection[0].relation",
            "a `metric` projection's relation is `snapshot`",
        ),
        (
            format!("{gated}compare = [\"k\"]\n"),
            "projection[0].compare",
            "a `metric` projection measures one metric",
        ),
        (
            "[[projection]]\nname = \"e\"\nmetric = \"b\"\n".to_owned(),
            "projection[0].metric",
            "is a `metric` projection's key",
        ),
        (
            format!(
                "{gated}\n{}",
                implementation("{ projection = \"m\", required = true }")
            ),
            "implementation[0].views[0].required",
            "measures a metric without `max_regression`",
        ),
        (
            format!(
                "{gated}host_dependent = true\n\n{}",
                implementation("{ projection = \"m\", required = true }")
            ),
            "implementation[0].views[0].required",
            "measures a host-dependent metric, which is reported only",
        ),
        (
            format!(
                "{gated}\n{}\n[[implementation]]\nname = \"b\"\ngiven = \"inputs\"\ncommand = \
                 [\"b\"]\nviews = [{{ projection = \"m\" }}]\n",
                implementation("{ projection = \"m\" }")
            ),
            "implementation[1].views[0].projection",
            "the projection `m` is a snapshot, and implementation[0] names it first",
        ),
    ] {
        assert_error(&format!("{SPEC}{text}"), key, message);
    }
}

/// `[result] cells` is replaced by `[[projection]]` (projections package, gate G4): a manifest
/// that writes it is refused with what replaces it.
#[test]
fn result_is_refused_with_what_replaces_it() {
    for text in [
        format!("{SPEC}[result]\ncells = [\"k\"]\n"),
        format!("result = 1\n{SPEC}"),
    ] {
        assert_error(&text, "result", "[result] is replaced by [[projection]]");
    }
}

// ---------------------------------------------------------------------------------------
// CF-40: one schema, two specification declarations.

/// Two premises, `A` and `B` (`equation:a#D`, `equation:b#D`), written out of order with a repeat.
const KRS_SPEC: &str = "[spec]\nkrs = { package = \"plus\", definition = \"main\" }\nassume_joined = [\"equation:b#0123456789abcdef0123456789abcdef\", \"equation:a#0123456789abcdef0123456789abcdef\", \"equation:b#0123456789abcdef0123456789abcdef\"]\n";
const A: &str = "equation:a#0123456789abcdef0123456789abcdef";
const B: &str = "equation:b#0123456789abcdef0123456789abcdef";

fn decode_file(text: &str) -> Result<ManifestFile, ManifestError> {
    ManifestFile::decode(text, Path::new("corpus"))
}

#[track_caller]
fn assert_file_error(text: &str, key: &str, message: &str) {
    let error = decode_file(text).expect_err("the manifest must be refused");
    assert_eq!(error.key, key, "{error}");
    assert!(error.message.contains(message), "{error}");
}

/// The specification a front end binds: the K a package emits (CF-14a's shape).
fn emitted() -> SpecSection {
    SpecSection {
        entry: "definition.k".into(),
        main_module: "PLUS".into(),
        syntax_module: None,
        include_dirs: vec![".".into()],
        md_selector: "k".into(),
        assume_joined: Vec::new(),
    }
}

#[test]
fn a_krs_spec_decodes_to_its_declaration() {
    let text = format!("{KRS_SPEC}[budget]\ntime_ms = 7\n[[program]]\nid = \"t1\"\ntext = \"1\"\n");
    let file = decode_file(&text).unwrap();
    assert_eq!(
        file.spec,
        SpecDecl::Krs(KrsSpec {
            package: "plus".into(),
            definition: "main".into(),
            assume_joined: vec![A.into(), B.into()],
        })
    );
    assert_eq!(file.directory, PathBuf::from("corpus"));
    assert_eq!(file.budget.time_ms, 7);
    assert_eq!(file.programs.len(), 1);
    // A K declaration decodes as before.
    assert!(matches!(decode_file(SPEC).unwrap().spec, SpecDecl::K(_)));
}

#[test]
fn a_krs_spec_refuses_every_key_its_front_end_supplies() {
    for key in [
        "entry",
        "main_module",
        "syntax_module",
        "include_dirs",
        "md_selector",
    ] {
        let value = if key == "include_dirs" {
            "[\".\"]"
        } else {
            "\"x\""
        };
        assert_file_error(
            &format!("{KRS_SPEC}{key} = {value}\n"),
            &format!("spec.{key}"),
            "not allowed with spec.krs: the krs front end supplies it",
        );
    }
    assert_file_error(
        "[spec]\nkrs = { package = \"p\", definition = \"main\", facet = \"main\" }\n",
        "spec.krs.facet",
        "unknown key",
    );
    // A flow names the package it is for: a declaration without it is refused, saying what to
    // add.
    assert_file_error(
        "[spec]\nkrs = { definition = \"main\" }\n",
        "spec.krs.package",
        "missing: a KRS flow names the package it is for; add `package = \"NAME\"`",
    );
    assert_file_error(
        "[spec]\nkrs = { package = \"\", definition = \"main\" }\n",
        "spec.krs.package",
        "must not be empty",
    );
    assert_file_error(
        "[spec]\nkrs = { package = \"p\" }\n",
        "spec.krs.definition",
        "missing",
    );
    assert_file_error(
        "[spec]\nkrs = { package = \"p\", definition = \"\" }\n",
        "spec.krs.definition",
        "must not be empty",
    );
    assert_file_error("[spec]\nkrs = \"main\"\n", "spec.krs", "expected a table");
}

#[test]
fn each_front_end_refuses_the_other_declaration() {
    // kink-flow's reading of a KRS corpus names the command to use.
    let error = error(KRS_SPEC);
    assert_eq!(error.key, "spec.krs", "{error}");
    assert!(error.message.contains("krs kink"), "{error}");
    // A K corpus is the specification it declares: no front end binds another.
    let error = decode_file(SPEC)
        .unwrap()
        .bind(Some(emitted()))
        .unwrap_err();
    assert_eq!(error.key, "spec.entry", "{error}");
    assert!(error.message.contains("kink-flow"), "{error}");
}

#[test]
fn binding_a_krs_spec_is_decoding_the_spec_written_out() {
    let programs = "[budget]\ntime_ms = 7\nwork_factor = 2\n\n[[projection]]\nname = \"k\"\n\
                    compare = [\"k\"]\n\n[[program]]\nid = \"t1\"\nfile = \"cases/t1.nat\"\n";
    let bound = decode_file(&format!("{KRS_SPEC}{programs}"))
        .unwrap()
        .bind(Some(emitted()))
        .unwrap();
    let written = decode(&format!(
        "[spec]\nentry = \"definition.k\"\nmain_module = \"PLUS\"\ninclude_dirs = [\".\"]\n\
         md_selector = \"k\"\nassume_joined = [{A:?}, {B:?}]\n{programs}"
    ))
    .unwrap();
    // The bound manifest also names the definition the flow is for, which a K flow has none of.
    assert_eq!(bound.definition.as_deref(), Some("plus:main"));
    assert_eq!(written.definition, None);
    // A case's `expect_for` names the KRS flow's definition by its facet, the K flow's by its
    // main module.
    assert_eq!(bound.expect_scope, "main");
    assert_eq!(written.expect_scope, "PLUS");
    assert_eq!(
        bound,
        FlowManifest {
            definition: bound.definition.clone(),
            expect_scope: bound.expect_scope.clone(),
            ..written
        }
    );
    // The declaration's premises are the corpus's, whatever the front end passes.
    let mut other = emitted();
    other.assume_joined = vec!["equation:z#0123456789abcdef0123456789abcdef".into()];
    let bound = decode_file(KRS_SPEC).unwrap().bind(Some(other)).unwrap();
    assert_eq!(bound.spec.assume_joined, [A, B]);
}

#[test]
fn a_bound_spec_stays_inside_the_manifest_directory() {
    let mut outside = emitted();
    outside.entry = "../definition.k".into();
    let error = decode_file(KRS_SPEC)
        .unwrap()
        .bind(Some(outside))
        .unwrap_err();
    assert_eq!(error.key, "spec.entry", "{error}");
    let mut include = emitted();
    include.include_dirs = vec!["/abs".into()];
    let error = decode_file(KRS_SPEC)
        .unwrap()
        .bind(Some(include))
        .unwrap_err();
    assert_eq!(error.key, "spec.include_dirs[0]", "{error}");
    let mut module = emitted();
    module.main_module = String::new();
    let error = decode_file(KRS_SPEC)
        .unwrap()
        .bind(Some(module))
        .unwrap_err();
    assert_eq!(error.key, "spec.main_module", "{error}");
}

#[test]
fn a_manifest_error_names_its_key() {
    // `ManifestError::new` is public, so a front end reports its own errors by key.
    let error = ManifestError::new("spec.krs.definition", "differs from --definition");
    assert_eq!(
        error.to_string(),
        "spec.krs.definition: differs from --definition"
    );
}

/// KINK-FINDING-NAMES: a premise that is no finding's name (of either grammar: the former
/// position names decode, and admission refuses them with what to write) is refused at decode.
#[test]
fn a_premise_that_is_no_name_is_refused_at_decode() {
    for premise in ["root:a b", "nonsense", "root:a,b#0123"] {
        assert_file_error(
            &format!(
                "[spec]\nkrs = {{ package = \"plus\", definition = \"main\" }}\nassume_joined = [{premise:?}]\n"
            ),
            "spec.assume_joined[0]",
            "malformed",
        );
    }
    for premise in [
        "spec.k:7:3,spec.k:8:3@root",
        "hook:spec.k:8:3",
        "root:a,b",
        "baseline:root:a,b#0123456789abcdef0123456789abcdef",
    ] {
        decode_file(&format!(
            "[spec]\nkrs = {{ package = \"plus\", definition = \"main\" }}\nassume_joined = [{premise:?}]\n"
        ))
        .unwrap_or_else(|error| panic!("{premise}: {error}"));
    }
}

/// A `metric` projection with `source = "definition"` counts the elements of an `[observe]`
/// channel of the definition's run (feedback R4). `run` judges it, so it is listed by default and
/// a mutation's `expect` may name it; its relation is the snapshot of its accepted baseline,
/// whose `metric` names the count; it takes no `metric` and no `host_dependent`, no
/// implementation's view may name it, and a step count is refused.
#[test]
fn a_definition_metric_projection_is_decoded_and_named() {
    let d = "[[projection]]\nname = \"d\"\nkind = \"metric\"\nsource = \"definition\"\n";
    let manifest = decode(&format!(
        "{SPEC}{OBSERVE}{d}count = {{ channel = \"writes\" }}\ndirection = \"lower\"\n\
         max_regression = {{ absolute = 2 }}\n\n\
         [[projection]]\nname = \"alloc\"\nkind = \"metric\"\nsource = \"implementation\"\n\
         metric = \"bytes\"\ndirection = \"lower\"\n"
    ))
    .unwrap();
    let writes = manifest.projection("d").unwrap();
    assert_eq!(
        writes.metric,
        Some(MetricSection {
            name: "channel:writes".into(),
            direction: Direction::Lower,
            max_regression: Some(MaxRegression::Absolute(2)),
            host_dependent: false,
            source: kink_flow::MetricSource::Definition(kink_flow::Count::Channel("writes".into())),
        })
    );
    assert_eq!(writes.relation, Relation::Snapshot);
    assert!(writes.is_definition_metric());
    assert!(!manifest.projection("alloc").unwrap().is_definition_metric());
    // `run` lists the definition's metrics, never an implementation's.
    assert_eq!(
        manifest
            .run_projections()
            .iter()
            .map(|p| p.name.as_str())
            .collect::<Vec<_>>(),
        ["d"]
    );
    let counted = format!("{d}count = {{ channel = \"ticks\" }}\ndirection = \"lower\"\n");
    decode(&format!(
        "{SPEC}{OBSERVE}[run]\nprojections = [\"d\"]\n\n{counted}"
    ))
    .unwrap();
    let list = kink_flow::MutationList::decode(
        "[[mutation]]\nid = \"m\"\nmisunderstanding = \"m\"\nexpect = { d = \"kill\" }\n\n  \
         [[mutation.edit]]\n  rule = \"r\"\n  find = \"a\"\n  replace = \"b\"\n",
    )
    .unwrap();
    list.check_projections(&manifest).unwrap();
    let named = manifest.projections_value().unwrap();
    assert_eq!(
        named[0],
        serde_json::json!({"name": "d", "kind": "metric", "source": "definition", "count":
            {"channel": "writes"}, "direction": "lower", "max_regression": {"absolute": 2},
            "relation": "snapshot"})
    );
    // An implementation's metric keeps the document it had: no `source`.
    assert_eq!(
        named[1],
        serde_json::json!({"name": "alloc", "kind": "metric", "metric": "bytes", "direction":
            "lower", "relation": "snapshot"})
    );
    for (text, key, message) in [
        (
            format!("{d}direction = \"lower\"\n"),
            "projection[0].count",
            "missing",
        ),
        (
            format!("{OBSERVE}{counted}metric = \"m\"\n"),
            "projection[0].metric",
            "a definition-sourced metric counts what `count` names",
        ),
        (
            format!("{OBSERVE}{counted}host_dependent = false\n"),
            "projection[0].host_dependent",
            "a fact of the definition",
        ),
        (
            format!("{d}count = \"steps\"\ndirection = \"lower\"\n"),
            "projection[0].count",
            "a run's step count is not a fact of the definition: k-rust merges equal final \
             leaves reached at different depths",
        ),
        (
            format!("{d}count = \"leaves\"\ndirection = \"lower\"\n"),
            "projection[0].count",
            "expected `{ channel = NAME }`",
        ),
        (
            format!("{d}count = {{ channel = \"ticks\", log = 1 }}\ndirection = \"lower\"\n"),
            "projection[0].count",
            "expected `{ channel = NAME }`",
        ),
        (
            format!("{OBSERVE}{d}count = {{ channel = \"tocks\" }}\ndirection = \"lower\"\n"),
            "projection[0].count.channel",
            "`tocks` is no channel of [observe]",
        ),
        (
            counted.clone(),
            "projection[0].count.channel",
            "the flow declares none",
        ),
        (
            "[[projection]]\nname = \"m\"\nkind = \"metric\"\nmetric = \"b\"\n\
             count = { channel = \"ticks\" }\ndirection = \"lower\"\n"
                .to_owned(),
            "projection[0].count",
            "is a definition-sourced metric's key",
        ),
        (
            "[[projection]]\nname = \"m\"\nkind = \"metric\"\nsource = \"spec\"\n".to_owned(),
            "projection[0].source",
            "expected `implementation`",
        ),
        (
            "[[projection]]\nname = \"e\"\nsource = \"definition\"\n".to_owned(),
            "projection[0].source",
            "is a `metric` projection's key",
        ),
        (
            format!(
                "{OBSERVE}{counted}\n[[implementation]]\nname = \"cli\"\ngiven = \"inputs\"\n\
                 command = [\"cli\"]\nviews = [{{ \
                 projection = \"d\" }}]\n"
            ),
            "implementation[0].views[0].projection",
            "measures nothing of the implementation",
        ),
    ] {
        assert_error(&format!("{SPEC}{text}"), key, message);
    }
}

/// The programs and the implementation the waiver tests name: `p`, which states no expectation,
/// `bad`, which states that it is rejected before it runs, and `cli`, with the view `accepts`.
const WAIVED: &str = "[[program]]\nid = \"p\"\ntext = \"1\"\n[[program]]\nid = \"bad\"\n\
                      text = \"1 +\"\nexpect = { rejected = \"parse\" }\n[[implementation]]\n\
                      name = \"cli\"\ngiven = \"inputs\"\ncommand = [\"cli\"]\n\
                      views = [{ name = \"accepts\", kind = \"accepts\" }]\n";

/// `[[waiver]]` decodes to what each check reads: a view waiver to its implementation, an
/// obligation waiver to the coverage section, with `cites` as written (a string, or an
/// obligation's array) and `[citations] form`.
#[test]
fn waivers_decode_to_what_each_check_reads() {
    use kink_flow::manifest::CitationForm;
    let manifest = decode(&format!(
        "{SPEC}{WAIVED}[citations]\nform = \"kk\"\n\
         [[waiver]]\ncheck = \"view\"\nimplementation = \"cli\"\nprogram = \"p\"\n\
         view = \"accepts\"\ncites = \"kk:t241-layout-kitem\"\nreason = \"the build refuses it\"\n\
         ticket = \"KK-WAVE0-S2-ADD-LIT\"\n\
         [[waiver]]\ncheck = \"obligation\"\nitem = \"rule:a\"\n\
         cites = [\"rule:b\", \"requirement:b:held\"]\nreason = \"b decides a\"\n"
    ))
    .unwrap();
    assert_eq!(manifest.coverage.citations, CitationForm::Kk);
    assert_eq!(
        manifest.implementations[0].differences[0].value(),
        serde_json::json!({"program": "p", "view": "accepts", "cites": "kk:t241-layout-kitem",
                           "reason": "the build refuses it", "ticket": "KK-WAVE0-S2-ADD-LIT"})
    );
    let waived = &manifest.coverage.argued[0];
    assert_eq!(
        (
            waived.item.as_str(),
            waived.argument.as_str(),
            &waived.cites
        ),
        (
            "rule:a",
            "b decides a",
            &vec!["rule:b".to_owned(), "requirement:b:held".to_owned()]
        )
    );
    // Without the form a citation is any nonblank text.
    let free = decode(&format!(
        "{SPEC}{WAIVED}[[waiver]]\ncheck = \"obligation\"\nitem = \"rule:a\"\n\
         cites = \"rule:a\"\nreason = \"r\"\n"
    ))
    .unwrap();
    assert_eq!(free.coverage.citations, CitationForm::Free);
    assert_eq!(free.coverage.argued[0].cites, ["rule:a"]);
    // A ticket is optional, one whole name kink never parses, and never a citation.
    assert_eq!(free.coverage.argued[0].ticket, None);
    assert_eq!(manifest.coverage.argued[0].ticket, None);
    let blank = decode(&format!(
        "{SPEC}{WAIVED}[[waiver]]\ncheck = \"obligation\"\nitem = \"rule:a\"\n\
         cites = \"rule:b\"\nreason = \"r\"\nticket = \" \"\n"
    ))
    .unwrap_err()
    .to_string();
    assert!(
        blank.contains("waiver[0].ticket") && blank.contains("blank"),
        "{blank}"
    );
    let number = decode(&format!(
        "{SPEC}{WAIVED}[[waiver]]\ncheck = \"obligation\"\nitem = \"rule:a\"\n\
         cites = \"rule:b\"\nreason = \"r\"\nticket = 7\n"
    ))
    .unwrap_err()
    .to_string();
    assert!(number.contains("waiver[0].ticket"), "{number}");
}

/// A waiver names a check a waiver accepts and takes only that check's keys, with `cites` and
/// `reason` nonblank; under `[citations] form = "kk"` an expectation or a view waiver cites a
/// catalogue entry by its full id, and an obligation waiver never cites the item it waives; one
/// determination is waived once, and an expectation waiver names a program whose expectation
/// the flow checks. Each refusal names the waiver's key.
#[test]
fn a_waiver_states_its_check_its_key_its_cites_and_its_reason() {
    let at = |rest: &str| format!("{SPEC}{WAIVED}{rest}");
    let kk = "[citations]\nform = \"kk\"\n";
    let view = |cites: &str| {
        format!(
            "[[waiver]]\ncheck = \"view\"\nimplementation = \"cli\"\nprogram = \"p\"\n\
             view = \"accepts\"\ncites = {cites}\nreason = \"r\"\n"
        )
    };
    let obligation = |item: &str, cites: &str| {
        format!(
            "[[waiver]]\ncheck = \"obligation\"\nitem = \"{item}\"\ncites = {cites}\nreason = \"r\"\n"
        )
    };
    let expectation = |program: &str, cites: &str| {
        format!(
            "[[waiver]]\ncheck = \"expectation\"\nprogram = \"{program}\"\ncites = {cites}\n\
             reason = \"r\"\nreaches = {{ ends = [\"<k> 3 </k>\"] }}\n"
        )
    };
    for (text, key, message) in [
        (
            at("[[waiver]]\ncheck = \"kill\"\ncites = \"c\"\nreason = \"r\"\n"),
            "waiver[0].check",
            "`kill` is no check a waiver accepts: `expectation`, `obligation`, `view`, `mutation`, \
             or a [[check]] of the flow (the flow declares no [[check]])",
        ),
        (
            at("[[waiver]]\nitem = \"rule:a\"\ncites = \"c\"\nreason = \"r\"\n"),
            "waiver[0].check",
            "missing required key",
        ),
        (
            at(
                "[[waiver]]\ncheck = \"obligation\"\nitem = \"rule:a\"\nprogram = \"p\"\n\
                cites = \"c\"\nreason = \"r\"\n",
            ),
            "waiver[0].program",
            "is no key of a waiver of `obligation`, which takes `item`, `invariant`",
        ),
        (
            at(
                "[[waiver]]\ncheck = \"view\"\nimplementation = \"cli\"\nprogram = \"p\"\n\
                view = \"accepts\"\nreason = \"r\"\n",
            ),
            "waiver[0].cites",
            "missing required key",
        ),
        (at(&view("\" \"")), "waiver[0].cites", "is blank"),
        (
            at(&obligation("rule:a", "[\"rule:b\", \"  \"]")),
            "waiver[0].cites[1]",
            "is blank",
        ),
        (
            at(&obligation("rule:a", "[\"rule:b\", \"rule:b\"]")),
            "waiver[0].cites[1]",
            "cites `rule:b` twice",
        ),
        (
            at(&view("[\"kk:t1-a\"]")),
            "waiver[0].cites",
            "expected a string",
        ),
        (
            at(
                "[[waiver]]\ncheck = \"obligation\"\nitem = \"rule:a\"\ncites = \"c\"\n\
                reason = \"\\t\"\n",
            ),
            "waiver[0].reason",
            "is blank",
        ),
        (
            at(&format!("{kk}{}", view("\"KK-WAVE0-S2\""))),
            "waiver[0].cites",
            "`KK-WAVE0-S2` is no catalogue entry's id",
        ),
        (
            at(&format!("{kk}{}", expectation("p", "\"kk:t241\""))),
            "waiver[0].cites",
            "`kk:t241` is no catalogue entry's id",
        ),
        (
            at(&format!(
                "{kk}{}",
                obligation("rule:a", "[\"rule:b\", \"rule:a\"]")
            )),
            "waiver[0].cites",
            "cites `rule:a`, the item it waives",
        ),
        (
            at(&format!(
                "{}{}",
                obligation("rule:a", "\"c\""),
                obligation("rule:a", "\"d\"")
            )),
            "waiver[1].item",
            "`rule:a` is waived twice",
        ),
        (
            at(&format!("{}{}", view("\"c\""), view("\"d\""))),
            "waiver[1]",
            "the verdict of `cli` on `p` under `accepts` is waived twice",
        ),
        (
            at(&expectation("p", "\"c\"")),
            "waiver[0].program",
            "`p` states no expectation this flow checks: the waiver accepts nothing",
        ),
        (
            at(&expectation("bad", "\"c\"")),
            "waiver[0].program",
            "`bad` states that it is rejected before it runs",
        ),
        (
            at("[citations]\nform = \"free\"\n"),
            "citations.form",
            "expected \"kk\"",
        ),
    ] {
        assert_error(&text, key, message);
    }
}

/// A mutation's `pending = { ticket, reason }` decodes beside the mutation, not in it, so nothing
/// that resolves or digests a mutation reads it; in a mutations directory it names the row by
/// its qualified id. Refused at decode, naming `mutation "ID".pending`: a value that is no table,
/// an unknown key, a missing or blank `ticket` or `reason`, a marker beside `expect`, and one on
/// a generated grammar set. A marker on a mutation a `[[waiver]] check = "mutation"` names is
/// refused where the list is read with its flow (`check_flow`, which `run` and `check
/// --mutations` call), at the same key.
#[test]
fn a_pending_marker_names_a_ticket_and_a_reason_and_nothing_else() {
    let edit = "\n  [[mutation.edit]]\n  rule = \"r\"\n  find = \"a\"\n  replace = \"b\"\n";
    let marked = |pending: &str| {
        format!("[[mutation]]\nid = \"m\"\nmisunderstanding = \"x\"\n{pending}\n{edit}")
    };
    let list = kink_flow::MutationList::decode(&marked(
        "pending = { ticket = \"T-1\", reason = \"the check does not refute C against notBool C\" }",
    ))
    .unwrap();
    assert_eq!(
        list.pending,
        vec![kink_flow::PendingMarker {
            mutation: "m".to_owned(),
            ticket: "T-1".to_owned(),
            reason: "the check does not refute C against notBool C".to_owned(),
        }]
    );
    assert_eq!(list.pending_of("m"), list.pending.first());
    // The mutation itself is the mutation without the marker.
    assert_eq!(
        list.mutations,
        kink_flow::MutationList::decode(&marked(""))
            .unwrap()
            .mutations
    );
    for (pending, key, message) in [
        (
            "pending = \"T-1\"",
            "mutation \"m\".pending",
            "expected a table",
        ),
        (
            "pending = { ticket = \"T\", reason = \"r\", zz = 1 }",
            "mutation \"m\".pending.zz",
            "unknown key",
        ),
        (
            "pending = { reason = \"r\" }",
            "mutation \"m\".pending.ticket",
            "missing required key",
        ),
        (
            "pending = { ticket = \"T\" }",
            "mutation \"m\".pending.reason",
            "missing required key",
        ),
        (
            "pending = { ticket = \" \", reason = \"r\" }",
            "mutation \"m\".pending.ticket",
            "must not be blank",
        ),
        (
            "pending = { ticket = \"T\", reason = \"\" }",
            "mutation \"m\".pending.reason",
            "must not be blank",
        ),
        (
            "pending = { ticket = 1, reason = \"r\" }",
            "mutation \"m\".pending.ticket",
            "expected a string",
        ),
        (
            "expect = \"kill\"\npending = { ticket = \"T\", reason = \"r\" }",
            "mutation \"m\".pending",
            "keep one of them",
        ),
        (
            "expect = { default = \"survive\" }\npending = { ticket = \"T\", reason = \"r\" }",
            "mutation \"m\".pending",
            "keep one of them",
        ),
    ] {
        let error = kink_flow::MutationList::decode(&marked(pending)).unwrap_err();
        assert_eq!(error.key, key, "{pending}: {error:?}");
        assert!(error.message.contains(message), "{pending}: {error:?}");
    }
    let error = kink_flow::MutationList::decode(
        "[[mutation]]\nid = \"g\"\ngrammar = \"default\"\npending = { ticket = \"T\", reason = \"r\" }\n",
    )
    .unwrap_err();
    assert_eq!(error.key, "mutation \"g\".pending", "{error:?}");
    assert!(error.message.contains("one by one"), "{error:?}");

    // A waiver of a pending mutation: refused by the list read with its flow, at the marker.
    let waiver = |id: &str| {
        format!(
            "{SPEC}[[waiver]]\ncheck = \"mutation\"\nmutation = \"{id}\"\ncites = \"c\"\nreason = \"r\"\n"
        )
    };
    let list = kink_flow::MutationList::decode(&format!(
        "{}\n[[mutation]]\nid = \"plain\"\nmisunderstanding = \"x\"\n{edit}",
        marked("pending = { ticket = \"T\", reason = \"r\" }")
    ))
    .unwrap();
    list.check_flow(&decode(&waiver("plain")).unwrap()).unwrap();
    let error = list.check_flow(&decode(&waiver("m")).unwrap()).unwrap_err();
    assert_eq!(error.key, "mutation \"m\".pending", "{error:?}");
    assert!(error.message.contains("keep one of them"), "{error:?}");

    // A mutations directory qualifies the marker's id as it qualifies the mutation's.
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "kink-flow-pending-directory-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("topic.toml"),
        marked("pending = { ticket = \"T\", reason = \"r\" }"),
    )
    .unwrap();
    let read = kink_flow::MutationList::read(&dir).unwrap();
    assert_eq!(read.mutations[0].id, "topic/m");
    assert_eq!(read.pending[0].mutation, "topic/m");
    std::fs::remove_dir_all(&dir).unwrap();
}

/// `[[coverage.pending]]`: tables of `flip`, `ticket` and `reason`, each nonblank, each flip
/// named at most once, and refusing any flip also waived by `[[waiver]] check = "obligation"`.
#[test]
fn coverage_pending_names_a_flip_ticket_and_reason_and_cannot_overlap_a_waiver() {
    let manifest = decode(&format!(
        "{SPEC}\n\
         [[coverage.pending]]\n\
         flip = \"flip--a+b--IntEqual\"\n\
         ticket = \"KR-101\"\n\
         reason = \"the consistency check leaves the flipped pair open\"\n\
         [[coverage.pending]]\n\
         flip = \"flip--c--flag\"\n\
         ticket = \"KR-102\"\n\
         reason = \"second open pair\"\n"
    ))
    .unwrap();
    assert_eq!(
        manifest.coverage.pending,
        vec![
            kink_flow::manifest::PendingFlip {
                flip: "flip--a+b--IntEqual".into(),
                ticket: "KR-101".into(),
                reason: "the consistency check leaves the flipped pair open".into(),
            },
            kink_flow::manifest::PendingFlip {
                flip: "flip--c--flag".into(),
                ticket: "KR-102".into(),
                reason: "second open pair".into(),
            },
        ]
    );

    for (snippet, key, message) in [
        (
            "[coverage]\npending = { flip = \"f\", ticket = \"T\", reason = \"r\" }\n",
            "coverage.pending",
            "expected [[coverage.pending]] tables",
        ),
        (
            "[[coverage.pending]]\nflip = \"f\"\nticket = \"T\"\nreason = \"r\"\nextra = 1\n",
            "coverage.pending[0].extra",
            "unknown key",
        ),
        (
            "[[coverage.pending]]\nticket = \"T\"\nreason = \"r\"\n",
            "coverage.pending[0].flip",
            "missing",
        ),
        (
            "[[coverage.pending]]\nflip = \" \"\nticket = \"T\"\nreason = \"r\"\n",
            "coverage.pending[0].flip",
            "is blank",
        ),
        (
            "[[coverage.pending]]\nflip = \"f\"\nreason = \"r\"\n",
            "coverage.pending[0].ticket",
            "missing",
        ),
        (
            "[[coverage.pending]]\nflip = \"f\"\nticket = \"\\t\"\nreason = \"r\"\n",
            "coverage.pending[0].ticket",
            "is blank",
        ),
        (
            "[[coverage.pending]]\nflip = \"f\"\nticket = \"T\"\n",
            "coverage.pending[0].reason",
            "missing",
        ),
        (
            "[[coverage.pending]]\nflip = \"f\"\nticket = \"T\"\nreason = \"\"\n",
            "coverage.pending[0].reason",
            "must not be empty",
        ),
        (
            "[[coverage.pending]]\nflip = \"f\"\nticket = \"T1\"\nreason = \"r1\"\n\
             [[coverage.pending]]\nflip = \"f\"\nticket = \"T2\"\nreason = \"r2\"\n",
            "coverage.pending[1].flip",
            "declared twice",
        ),
        (
            "[[coverage.pending]]\nflip = \"f\"\nticket = \"T\"\nreason = \"r\"\n\
             [[waiver]]\ncheck = \"obligation\"\nitem = \"f\"\ncites = \"c\"\nreason = \"w\"\n",
            "waiver[0].item",
            "both waived and [[coverage.pending]]",
        ),
        (
            "[[waiver]]\ncheck = \"obligation\"\nitem = \"f\"\ncites = \"c\"\nreason = \"w\"\n\
             [[coverage.pending]]\nflip = \"f\"\nticket = \"T\"\nreason = \"r\"\n",
            "waiver[0].item",
            "both waived and [[coverage.pending]]",
        ),
    ] {
        let error = decode(&format!("{SPEC}\n{snippet}")).unwrap_err();
        assert_eq!(error.key, key, "{snippet}: {error:?}");
        assert!(error.message.contains(message), "{snippet}: {error:?}");
    }
}

/// `[[waiver]] check = "mutation"`: decoded with its `mutation`, `cites`, `reason` and `ticket`,
/// once per mutation, its cite a catalogue id under `[citations] form = "kk"`; `run` checks it
/// against its list (`MutationList::check_waivers`): a mutation the list does not name, a
/// generated set rather than one of its rows, and a mutation that states `expect` (a control's
/// `survive`, the opposite claim, or `kill`) are refused; a written mutation without `expect`,
/// and a row of a generated set, are accepted.
#[test]
fn a_mutation_waiver_names_a_mutation_the_list_holds_that_states_no_expectation() {
    let waiver = |id: &str| {
        format!(
            "[[waiver]]\ncheck = \"mutation\"\nmutation = \"{id}\"\ncites = \"kk:t1-a\"\n\
             reason = \"r\"\nticket = \"T\"\n"
        )
    };
    let manifest = decode(&format!("{SPEC}{}", waiver("plain"))).unwrap();
    assert_eq!(
        manifest.mutation_waivers,
        vec![kink_flow::manifest::MutationWaiver {
            mutation: "plain".to_owned(),
            cites: "kk:t1-a".to_owned(),
            reason: "r".to_owned(),
            ticket: Some("T".to_owned()),
            while_waived: Vec::new(),
        }]
    );
    assert_error(
        &format!("{SPEC}{}{}", waiver("plain"), waiver("plain")),
        "waiver[1].mutation",
        "`plain` is waived twice",
    );
    assert_error(
        &format!(
            "{SPEC}[citations]\nform = \"kk\"\n[[waiver]]\ncheck = \"mutation\"\nmutation = \"m\"\n\
             cites = \"free text\"\nreason = \"r\"\n"
        ),
        "waiver[0].cites",
        "no catalogue entry's id",
    );
    assert_error(
        &format!(
            "{SPEC}[[waiver]]\ncheck = \"mutation\"\nmutation = \"m\"\nprogram = \"p\"\ncites = \"c\"\nreason = \"r\"\n"
        ),
        "waiver[0].program",
        "is no key of a waiver of `mutation`",
    );
    // `while_waived`: a nonempty array of nonblank program ids, none twice, as written; whether
    // each has an expectation waiver is `run`'s to judge, so decode takes any id.
    let while_waived = |value: &str| {
        format!(
            "{SPEC}[[waiver]]\ncheck = \"mutation\"\nmutation = \"m\"\ncites = \"c\"\n\
             reason = \"r\"\nwhile_waived = {value}\n"
        )
    };
    assert_eq!(
        decode(&while_waived("[\"b\", \"a\"]"))
            .unwrap()
            .mutation_waivers[0]
            .while_waived,
        ["b", "a"]
    );
    for (value, key, message) in [
        ("[]", "waiver[0].while_waived", "names no program"),
        (
            "\"p\"",
            "waiver[0].while_waived",
            "expected a nonempty array",
        ),
        ("[\"p\", \" \"]", "waiver[0].while_waived[1]", "is blank"),
        (
            "[\"p\", \"p\"]",
            "waiver[0].while_waived[1]",
            "names `p` twice",
        ),
        ("[1]", "waiver[0].while_waived[0]", "expected a string"),
    ] {
        assert_error(&while_waived(value), key, message);
    }
    assert_error(
        &format!(
            "{SPEC}[[waiver]]\ncheck = \"view\"\nimplementation = \"cli\"\nprogram = \"p\"\n\
             view = \"v\"\ncites = \"c\"\nreason = \"r\"\nwhile_waived = [\"p\"]\n"
        ),
        "waiver[0].while_waived",
        "is no key of a waiver of `view`",
    );
    let edit = "\n  [[mutation.edit]]\n  rule = \"r\"\n  find = \"a\"\n  replace = \"b\"\n";
    let list = kink_flow::MutationList::decode(&format!(
        "[[mutation]]\nid = \"plain\"\nmisunderstanding = \"m\"\n{edit}\n\
         [[mutation]]\nid = \"control\"\nmisunderstanding = \"m\"\nexpect = \"survive\"\n{edit}\n\
         [[mutation]]\nid = \"claimed\"\nmisunderstanding = \"m\"\nexpect = \"kill\"\n{edit}"
    ))
    .unwrap();
    list.check_waivers(&manifest).unwrap();
    for (id, refusal) in [
        ("absent", "names no mutation of the list"),
        ("control", "a control no corpus should kill"),
        ("claimed", "already says what the corpus gives it"),
    ] {
        let manifest = decode(&format!("{SPEC}{}", waiver(id))).unwrap();
        let error = list.check_waivers(&manifest).unwrap_err();
        assert_eq!(error.key, format!("waiver of mutation \"{id}\""));
        assert!(error.message.contains(refusal), "{id}: {error:?}");
        assert_eq!(list.check_flow(&manifest).unwrap_err(), error);
    }
}

/// `[[implementation]] memory_mb`, the declared peak of one run in MiB that `compare --jobs`
/// admits it by: absent where undeclared (and then not in the declaration's value), a positive
/// integer where written, and refused, naming the key, as zero, negative or not an integer.
#[test]
fn an_implementation_declares_its_peak_memory_in_mib() {
    let implementation = |keys: &str| {
        format!(
            "{SPEC}[[implementation]]\nname = \"x\"\ncommand = [\"x\"]\ngiven = \
             \"inputs\"\n{keys}views = [{{ name = \"end\" }}]\n"
        )
    };
    let absent = decode(&implementation(""))
        .unwrap()
        .implementations
        .remove(0);
    assert_eq!(absent.memory_mb, None);
    assert!(absent.value().get("memory_mb").is_none());
    let set = decode(&implementation("memory_mb = 43008\n"))
        .unwrap()
        .implementations
        .remove(0);
    assert_eq!(set.memory_mb, Some(43_008));
    assert_eq!(set.value()["memory_mb"], 43_008);
    for (keys, message) in [
        ("memory_mb = 0\n", "must be positive"),
        ("memory_mb = -4\n", "must be positive"),
        ("memory_mb = 2.5\n", "expected an integer"),
        ("memory_mb = \"16G\"\n", "expected an integer"),
    ] {
        assert_error(
            &implementation(keys),
            "implementation[0].memory_mb",
            message,
        );
    }
}

/// `[owed] programs` names the list of the programs that owe a value (a8's ruling Q30): read at
/// decode, with its source, its digest and its ids, each a program of the flow. A list naming a
/// program the flow does not have, one twice, a blank source, another key or a missing file is
/// refused, naming `owed.programs`; an unknown key of `[owed]` is refused too.
#[test]
fn owed_names_a_list_of_the_flows_programs() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-manifest-owed-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let programs = "[[program]]\nid = \"one\"\ntext = \"1\"\n\n[[program]]\nid = \"two\"\ntext = \"2\"\n";
    let manifest = format!("{SPEC}{programs}\n[owed]\nprograms = \"OWED.toml\"\n");
    let list = |text: &str| std::fs::write(dir.join("OWED.toml"), text).unwrap();
    let decoded = || FlowManifest::decode(&manifest, &dir);
    // No `[owed]`: no list.
    assert_eq!(
        FlowManifest::decode(&format!("{SPEC}{programs}"), &dir)
            .unwrap()
            .owed,
        None
    );
    let text = "source = \"boundary slice 3\"\nprograms = [\"two\"]\n";
    list(text);
    let owed = decoded().unwrap().owed.unwrap();
    assert_eq!(
        (
            owed.path.as_str(),
            owed.source.as_str(),
            owed.programs.iter().map(String::as_str).collect::<Vec<_>>(),
            owed.sha256
        ),
        (
            "OWED.toml",
            "boundary slice 3",
            vec!["two"],
            kink_patch::sha256(text.as_bytes())
        )
    );
    for (text, message) in [
        ("source = \"s\"\nprograms = [\"three\"]\n", "no program of this flow"),
        ("source = \"s\"\nprograms = [\"one\", \"one\"]\n", "twice"),
        ("source = \" \"\nprograms = [\"one\"]\n", "`source` must be a nonblank string"),
        ("source = \"s\"\nprograms = [\"one\"]\nverdict = \"inside\"\n", "unknown key `verdict`"),
        ("source = \"s\"\nprograms = \"one\"\n", "`programs` must be an array"),
    ] {
        list(text);
        let error = decoded().expect_err(text);
        assert_eq!(error.key, "owed.programs", "{error}");
        assert!(error.message.contains(message), "{text}: {error}");
    }
    std::fs::remove_file(dir.join("OWED.toml")).unwrap();
    let error = decoded().expect_err("a missing list");
    assert!(error.message.contains("cannot read the list"), "{error}");
    let error =
        FlowManifest::decode(&format!("{SPEC}{programs}\n[owed]\nlist = \"OWED.toml\"\n"), &dir)
            .expect_err("an unknown key");
    assert!(error.key.starts_with("owed"), "{error}");
}
