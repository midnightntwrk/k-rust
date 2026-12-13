//! Production collector rendering contract.

use krs_cli::{
    CargoMetadata, CollectorPlan, CollectorRuntime, DefinitionRequest, FacetSelector,
    GeneratedCollector, KrsCfg, PackageSelector, PlanningErrorKind, RegistrationMode, RuntimeCrate,
};
use krs_test_support::temp_dir;
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::time::{Duration, SystemTime};
use toml_edit::DocumentMut;

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "One generated package, checked file by file, its profile included."
)]
fn production_collector_owns_the_complete_collection_entrypoint() {
    let metadata = CargoMetadata::from_json(
        &serde_json::to_vec(&json!({
            "packages": [{
                "id": "language 0.1.0 (path+file:///language)",
                "name": "language",
                "version": "0.1.0",
                "source": null,
                "manifest_path": "/language/Cargo.toml",
                "metadata": {
                    "krs": {
                        "k-namespace": "ORG-EXAMPLE-LANGUAGE",
                        "definitions": { "main": {} }
                    }
                },
                "targets": [{
                    "name": "language",
                    "kind": ["lib"],
                    "crate_types": ["lib"]
                }]
            }],
            "resolve": { "nodes": [{
                "id": "language 0.1.0 (path+file:///language)",
                "features": [],
                "dependencies": []
            }] },
            "workspace_members": ["language 0.1.0 (path+file:///language)"]
        }))
        .unwrap(),
    )
    .unwrap();
    let plan = CollectorPlan::resolve_definition(
        &metadata,
        &DefinitionRequest {
            root: FacetSelector {
                package: PackageSelector::Name("language".to_owned()),
                definition: "main".to_owned(),
            },
            dependencies: Vec::new(),
            host_target: "x86_64-unknown-linux-gnu".to_owned(),
            cfg: Vec::new(),
        },
        CollectorRuntime {
            host_manifest: PathBuf::from("/tool/krs/Cargo.toml"),
            collector_manifest: PathBuf::from("/tool/krs-collector/Cargo.toml"),
            workspace_crates: BTreeMap::new(),
        },
    )
    .unwrap();
    assert!(plan.is_production());

    let generated = GeneratedCollector::from_plan(&plan).unwrap();
    assert_cargo_config(&metadata, &generated);
    let manifest = String::from_utf8(generated.manifest).unwrap();
    let source = String::from_utf8(generated.main_source).unwrap();
    let selection = String::from_utf8(generated.canonical_selection).unwrap();

    assert!(manifest.contains("__krs_host_runtime = { package = \"krs\""));
    assert!(manifest.contains("__krs_collector_runtime = { package = \"krs-collector\""));
    // KRS's own crates and the libraries they call are optimized; the user's crates keep the
    // development profile.
    assert!(manifest.contains(
        "\n[workspace]\n\n[profile.dev]\ndebug = 0\n\n[profile.dev.package.krs]\nopt-level = 3\n"
    ));
    for package in [
        "krs-macros",
        "krs-collector",
        "krs-ir",
        "krs-syntax",
        "syn",
        "serde_json",
    ] {
        assert!(manifest.contains(&format!(
            "\n[profile.dev.package.{package}]\nopt-level = 3\n"
        )));
    }
    assert!(!manifest.contains("[profile.dev.package.language]"));
    assert!(!manifest.contains("[profile.dev.package.\"*\"]"));
    assert!(manifest.ends_with("\n[profile.dev.package.equivalent]\nopt-level = 3\n"));
    let package_name = manifest
        .lines()
        .find(|line| line.starts_with("name = "))
        .unwrap();
    assert!(package_name.starts_with("name = \"krs-generated-collector-"));
    assert_ne!(package_name, "name = \"krs-generated-collector\"");
    assert!(source.contains("__krs_host_runtime::host_descriptors()"));
    assert!(source.contains("__krs_host_runtime::builtin_registry,"));
    assert!(source.contains("__krs_collector_runtime::run_collector("));
    assert!(!source.contains("SELECTED_FACETS"));
    assert!(!selection.contains("/language"));
    assert!(!selection.contains("/tool"));

    let mut alternate_metadata = metadata;
    alternate_metadata.packages[0].metadata["krs"]["k-namespace"] = json!("ORG-EXAMPLE-ALTERNATE");
    let alternate_plan = CollectorPlan::resolve_definition(
        &alternate_metadata,
        &DefinitionRequest {
            root: FacetSelector {
                package: PackageSelector::Name("language".to_owned()),
                definition: "main".to_owned(),
            },
            dependencies: Vec::new(),
            host_target: "x86_64-unknown-linux-gnu".to_owned(),
            cfg: Vec::new(),
        },
        CollectorRuntime {
            host_manifest: PathBuf::from("/tool/krs/Cargo.toml"),
            collector_manifest: PathBuf::from("/tool/krs-collector/Cargo.toml"),
            workspace_crates: BTreeMap::new(),
        },
    )
    .unwrap();
    let alternate_manifest = String::from_utf8(
        GeneratedCollector::from_plan(&alternate_plan)
            .unwrap()
            .manifest,
    )
    .unwrap();
    let alternate_package_name = alternate_manifest
        .lines()
        .find(|line| line.starts_with("name = "))
        .unwrap();
    assert_ne!(package_name, alternate_package_name);
}

fn assert_cargo_config(metadata: &CargoMetadata, generated: &GeneratedCollector) {
    let cargo_config = String::from_utf8(generated.cargo_config.clone()).unwrap();
    let config: DocumentMut = cargo_config.parse().unwrap();
    assert_eq!(
        config["build"]["target"].as_str(),
        Some("x86_64-unknown-linux-gnu")
    );
    assert!(config["build"]["rustflags"].as_array().unwrap().is_empty());
    let cfg_plan = CollectorPlan::resolve_definition(
        metadata,
        &DefinitionRequest {
            root: FacetSelector {
                package: PackageSelector::Name("language".to_owned()),
                definition: "main".to_owned(),
            },
            dependencies: Vec::new(),
            host_target: "x86_64-unknown-linux-gnu".to_owned(),
            cfg: vec![KrsCfg {
                key: "backend".to_owned(),
                value: Some("llvm".to_owned()),
            }],
        },
        CollectorRuntime {
            host_manifest: PathBuf::from("/tool/krs/Cargo.toml"),
            collector_manifest: PathBuf::from("/tool/krs-collector/Cargo.toml"),
            workspace_crates: BTreeMap::new(),
        },
    )
    .unwrap();
    let cfg_config = String::from_utf8(
        GeneratedCollector::from_plan(&cfg_plan)
            .unwrap()
            .cargo_config,
    )
    .unwrap();
    let config: DocumentMut = cfg_config.parse().unwrap();
    let flags = config["build"]["rustflags"].as_array().unwrap();
    assert_eq!(
        flags
            .iter()
            .map(|flag| flag.as_str().unwrap())
            .collect::<Vec<_>>(),
        [
            "--check-cfg=cfg(backend,values(\"llvm\"))",
            "--cfg=backend=\"llvm\""
        ]
    );
}

fn explicit_metadata(krs_features: &[&str], helper: bool) -> CargoMetadata {
    let language = "language 0.1.0 (path+file:///language)";
    let facade = "krs 0.1.0 (path+file:///tool/krs)";
    let helper_id = "helper 0.1.0 (path+file:///helper)";
    let mut packages = vec![
        json!({
            "id": language,
            "name": "language",
            "version": "0.1.0",
            "source": null,
            "manifest_path": "/language/Cargo.toml",
            "metadata": {
                "krs": {
                    "k-namespace": "ORG-EXAMPLE-LANGUAGE",
                    "definitions": { "main": {} }
                }
            },
            "targets": [{ "name": "language", "kind": ["lib"], "crate_types": ["lib"] }]
        }),
        json!({
            "id": facade,
            "name": "krs",
            "version": "0.1.0",
            "source": null,
            "manifest_path": "/tool/krs/Cargo.toml",
            "targets": [{ "name": "krs", "kind": ["lib"], "crate_types": ["lib"] }]
        }),
    ];
    let mut language_dependencies = vec![facade];
    let mut nodes = vec![json!({ "id": facade, "features": krs_features, "dependencies": [] })];
    if helper {
        packages.push(json!({
            "id": helper_id,
            "name": "helper",
            "version": "0.1.0",
            "source": null,
            "manifest_path": "/helper/Cargo.toml",
            "targets": [{ "name": "helper", "kind": ["lib"], "crate_types": ["lib"] }]
        }));
        nodes.push(json!({ "id": helper_id, "features": [], "dependencies": [facade] }));
        language_dependencies.push(helper_id);
    }
    nodes.push(json!({ "id": language, "features": [], "dependencies": language_dependencies }));
    CargoMetadata::from_json(
        &serde_json::to_vec(&json!({
            "packages": packages,
            "resolve": { "nodes": nodes },
            "workspace_members": [language]
        }))
        .unwrap(),
    )
    .unwrap()
}

fn explicit_plan(metadata: &CargoMetadata) -> CollectorPlan {
    CollectorPlan::resolve_definition(
        metadata,
        &DefinitionRequest {
            root: FacetSelector {
                package: PackageSelector::Name("language".to_owned()),
                definition: "main".to_owned(),
            },
            dependencies: Vec::new(),
            host_target: "x86_64-unknown-linux-gnu".to_owned(),
            cfg: Vec::new(),
        },
        CollectorRuntime {
            host_manifest: PathBuf::from("/tool/krs/Cargo.toml"),
            collector_manifest: PathBuf::from("/tool/krs-collector/Cargo.toml"),
            workspace_crates: BTreeMap::new(),
        },
    )
    .unwrap()
}

#[test]
fn explicit_registration_collector_reads_semantics_tables_without_inventory() {
    let plan = explicit_plan(&explicit_metadata(&[], false));
    assert_eq!(plan.registration(), RegistrationMode::Inventory);
    let inventory = GeneratedCollector::from_plan(&plan).unwrap();

    let plan = plan.with_explicit_registration().unwrap();
    assert_eq!(plan.registration(), RegistrationMode::Explicit);
    let generated = GeneratedCollector::from_plan(&plan).unwrap();
    let manifest = String::from_utf8(generated.manifest.clone()).unwrap();
    let source = String::from_utf8(generated.main_source.clone()).unwrap();

    assert!(manifest.contains(
        "__krs_host_runtime = { package = \"krs\", path = \"/tool/krs\", default-features = false }"
    ));
    assert!(manifest.contains(
        "__krs_collector_runtime = { package = \"krs-collector\", path = \"/tool/krs-collector\" }"
    ));
    assert!(source.contains(
        "let tables: &[&__krs_host_runtime::__private::RegistrationTable] = &[\n        &language::__KRS_REGISTRATIONS,\n    ];\n"
    ));
    assert!(source.contains("__krs_host_runtime::host_descriptors_from(tables)"));
    assert!(!source.contains("host_descriptors()"));
    // Explicit registration leaves `inventory` out of KRS's graph, so no override names it.
    assert!(manifest.contains("\n[profile.dev.package.krs]\nopt-level = 3\n"));
    assert!(!manifest.contains("[profile.dev.package.inventory]"));
    let inventory_manifest = String::from_utf8(inventory.manifest.clone()).unwrap();
    assert!(inventory_manifest.contains("\n[profile.dev.package.inventory]\nopt-level = 3\n"));
    assert_eq!(generated.canonical_selection, inventory.canonical_selection);
    assert_ne!(generated.main_source, inventory.main_source);
}

#[test]
fn explicit_registration_rejects_an_active_inventory_feature() {
    let plan = explicit_plan(&explicit_metadata(&["default", "inventory"], false));
    let error = plan.with_explicit_registration().unwrap_err();
    assert_eq!(error.kind(), PlanningErrorKind::InventoryFeatureActive);
}

#[test]
fn explicit_registration_rejects_an_unselected_krs_dependent() {
    let plan = explicit_plan(&explicit_metadata(&[], true));
    let error = plan.with_explicit_registration().unwrap_err();
    assert_eq!(error.kind(), PlanningErrorKind::UnregisteredKrsDependent);
    assert!(error.to_string().contains("helper 0.1.0"));
}

#[test]
fn writing_an_unchanged_collector_preserves_generated_file_mtimes() {
    let temporary = temp_dir();
    let output = temporary.path().join("collector");
    let generated =
        GeneratedCollector::from_plan(&explicit_plan(&explicit_metadata(&[], false))).unwrap();
    generated.write_to(&output).unwrap();

    let files = [
        ".krs-collector",
        "Cargo.toml",
        "src/main.rs",
        ".cargo/config.toml",
        "krs-selection.json",
    ];
    let old = SystemTime::UNIX_EPOCH + Duration::from_secs(1_700_000_000);
    for file in files {
        fs::OpenOptions::new()
            .write(true)
            .open(output.join(file))
            .unwrap()
            .set_modified(old)
            .unwrap();
    }

    generated.write_to(&output).unwrap();
    for file in files {
        assert_eq!(
            fs::metadata(output.join(file)).unwrap().modified().unwrap(),
            old,
            "{file}"
        );
    }
}

const HOOKS_LANGUAGE: &str = "language 0.1.0 (path+file:///language)";
const HOOKS_BASE: &str = "base 0.1.0 (path+file:///base)";
const LANGUAGE_HOOKS: &str = "language-hooks 0.2.0 (path+file:///language-hooks)";
const BASE_HOOKS: &str = "base-hooks 0.1.0 (path+file:///base-hooks)";

/// A semantics package `language` depending on the semantics package `base` and on its hooks
/// crate `language-hooks` under the name `my_hooks` (an edge of kind `hooks_edge`, `None` for a
/// normal one), with `language_hooks` and `base_hooks` as the packages' `hooks` metadata; `base`
/// depends on `base-hooks` as `base_hooks`.
fn hooks_metadata(
    language_hooks: Option<serde_json::Value>,
    base_hooks: Option<serde_json::Value>,
    hooks_edge: Option<&str>,
) -> CargoMetadata {
    let package = |id: &str, name: &str, version: &str, krs: Option<serde_json::Value>| {
        json!({
            "id": id,
            "name": name,
            "version": version,
            "source": null,
            "manifest_path": format!("/{name}/Cargo.toml"),
            "metadata": krs.map_or_else(|| json!({}), |krs| json!({ "krs": krs })),
            "targets": [{
                "name": name.replace('-', "_"),
                "kind": ["lib"],
                "crate_types": ["lib"]
            }]
        })
    };
    let semantics = |namespace: &str, definition: &str, hooks: Option<serde_json::Value>| {
        let mut krs = json!({ "k-namespace": namespace, "definitions": { definition: {} } });
        if let Some(hooks) = hooks {
            krs["hooks"] = hooks;
        }
        krs
    };
    let edge = |name: &str, pkg: &str, kind: Option<&str>| json!({ "name": name, "pkg": pkg, "dep_kinds": [{ "kind": kind, "target": null }] });
    CargoMetadata::from_json(
        &serde_json::to_vec(&json!({
            "packages": [
                package(HOOKS_LANGUAGE, "language", "0.1.0", Some(semantics("ORG-EXAMPLE-LANGUAGE", "main", language_hooks))),
                package(HOOKS_BASE, "base", "0.1.0", Some(semantics("ORG-EXAMPLE-BASE", "core", base_hooks))),
                package(LANGUAGE_HOOKS, "language-hooks", "0.2.0", None),
                package(BASE_HOOKS, "base-hooks", "0.1.0", None),
            ],
            "resolve": { "nodes": [
                {
                    "id": HOOKS_LANGUAGE,
                    "features": [],
                    "dependencies": [HOOKS_BASE, LANGUAGE_HOOKS],
                    "deps": [
                        edge("base", HOOKS_BASE, None),
                        edge("my_hooks", LANGUAGE_HOOKS, hooks_edge),
                    ]
                },
                {
                    "id": HOOKS_BASE,
                    "features": [],
                    "dependencies": [BASE_HOOKS],
                    "deps": [edge("base_hooks", BASE_HOOKS, None)]
                },
                { "id": LANGUAGE_HOOKS, "features": [], "dependencies": [] },
                { "id": BASE_HOOKS, "features": [], "dependencies": [] },
            ] },
            "workspace_members": [HOOKS_LANGUAGE]
        }))
        .unwrap(),
    )
    .unwrap()
}

fn hooks_plan(metadata: &CargoMetadata) -> Result<CollectorPlan, krs_cli::PlanningError> {
    CollectorPlan::resolve_definition(
        metadata,
        &DefinitionRequest {
            root: FacetSelector {
                package: PackageSelector::Name("language".to_owned()),
                definition: "main".to_owned(),
            },
            dependencies: vec![FacetSelector {
                package: PackageSelector::Name("base".to_owned()),
                definition: "core".to_owned(),
            }],
            host_target: "x86_64-unknown-linux-gnu".to_owned(),
            cfg: Vec::new(),
        },
        CollectorRuntime {
            host_manifest: PathBuf::from("/tool/krs/Cargo.toml"),
            collector_manifest: PathBuf::from("/tool/krs-collector/Cargo.toml"),
            workspace_crates: BTreeMap::new(),
        },
    )
}

/// A package's `hooks` metadata names its hooks crate by the crate name its library depends on
/// it by; the crate's package, and the namespace, reach the facet, the canonical selection, the
/// package context and the generated collector. A package without one has no `hooks` key.
#[test]
fn a_hooks_crate_reaches_the_selection_the_contexts_and_the_generated_collector() {
    let metadata = hooks_metadata(
        Some(json!({ "crate": "my_hooks", "namespace": "MYHOOKS" })),
        None,
        None,
    );
    let plan = hooks_plan(&metadata).unwrap();
    let language = plan
        .facets()
        .iter()
        .find(|facet| facet.package_name == "language")
        .unwrap();
    let hooks = language.hooks.as_ref().unwrap();
    assert_eq!(
        (
            hooks.crate_name.as_str(),
            hooks.namespace.as_str(),
            hooks.package_name.as_str(),
            hooks.package_version.as_str()
        ),
        ("my_hooks", "MYHOOKS", "language-hooks", "0.2.0")
    );
    assert!(
        plan.facets()
            .iter()
            .filter(|facet| facet.package_name != "language")
            .all(|facet| facet.hooks.is_none())
    );

    let contexts = plan.package_contexts().unwrap();
    let settings = contexts
        .iter()
        .map(|context| {
            (
                context.package().cargo_name().to_owned(),
                context.hooks().cloned(),
            )
        })
        .collect::<Vec<_>>();
    assert!(settings.contains(&(
        "language".to_owned(),
        Some(krs_ir::HooksSettings {
            crate_name: "my_hooks".to_owned(),
            namespace: "MYHOOKS".to_owned(),
        })
    )));
    assert!(settings.contains(&("base".to_owned(), None)));

    let generated = GeneratedCollector::from_plan(&plan).unwrap();
    let canonical = String::from_utf8(generated.canonical_selection).unwrap();
    assert_eq!(canonical.matches("\"hooks\"").count(), 1, "{canonical}");
    assert!(
        canonical.contains(
            "\"hooks\": {\n        \"crate\": \"my_hooks\",\n        \"namespace\": \"MYHOOKS\",\n        \"package\": \"language-hooks\",\n        \"version\": \"0.2.0\"\n      }"
        ),
        "{canonical}"
    );
    assert!(!canonical.contains("/language-hooks"), "{canonical}");
    let source = String::from_utf8(generated.main_source).unwrap();
    assert!(
        source.contains(
            ".with_hooks(\"my_hooks\", \"MYHOOKS\", \"language-hooks\", \"0.2.0\", std::path::Path::new(\"/language-hooks/Cargo.toml\")),\n"
        ),
        "{source}"
    );
    assert_eq!(source.matches(".with_hooks(").count(), 1, "{source}");

    // Without the metadata, no key: a selection without hooks keeps its canonical bytes.
    let plan = hooks_plan(&hooks_metadata(None, None, None)).unwrap();
    let canonical = String::from_utf8(plan.canonical_selection_json().unwrap()).unwrap();
    assert!(!canonical.contains("hooks"), "{canonical}");
    assert!(plan.facets().iter().all(|facet| facet.hooks.is_none()));
    let source =
        String::from_utf8(GeneratedCollector::from_plan(&plan).unwrap().main_source).unwrap();
    assert!(!source.contains(".with_hooks("), "{source}");
}

/// The crate name must be a normal dependency of the package's library: the name of a
/// dev-dependency, or no dependency, names nothing the library's productions can reach.
#[test]
fn a_hooks_crate_name_no_normal_dependency_has_is_refused() {
    for (crate_name, edge) in [("my_hooks", Some("dev")), ("other_hooks", None)] {
        let metadata = hooks_metadata(
            Some(json!({ "crate": crate_name, "namespace": "MYHOOKS" })),
            None,
            edge,
        );
        let error = hooks_plan(&metadata).unwrap_err();
        assert_eq!(error.kind(), PlanningErrorKind::InvalidHooksMetadata);
        assert!(
            error.to_string().contains(&format!(
                "names its hooks crate `{crate_name}`, but its library has no normal dependency of that crate name"
            )),
            "{error}"
        );
    }
}

/// A hooks crate is built on its own, so a selected semantics package is not one.
#[test]
fn a_selected_semantics_package_is_no_hooks_crate() {
    let metadata = hooks_metadata(
        Some(json!({ "crate": "base", "namespace": "MYHOOKS" })),
        None,
        None,
    );
    let error = hooks_plan(&metadata).unwrap_err();
    assert_eq!(error.kind(), PlanningErrorKind::InvalidHooksMetadata);
    assert!(
        error
            .to_string()
            .contains("names the selected semantics package `base` as its hooks crate `base`"),
        "{error}"
    );
}

/// A hook name `NS.f` names one package's entry, so two selected packages may not give their
/// hooks one namespace.
#[test]
fn two_packages_may_not_share_a_hook_namespace() {
    let metadata = hooks_metadata(
        Some(json!({ "crate": "my_hooks", "namespace": "SHARED" })),
        Some(json!({ "crate": "base_hooks", "namespace": "SHARED" })),
        None,
    );
    let error = hooks_plan(&metadata).unwrap_err();
    assert_eq!(error.kind(), PlanningErrorKind::InvalidHooksMetadata);
    assert!(
        error
            .to_string()
            .contains("hook namespace `SHARED` is given by the hooks crates of both"),
        "{error}"
    );

    let metadata = hooks_metadata(
        Some(json!({ "crate": "my_hooks", "namespace": "LANGUAGE" })),
        Some(json!({ "crate": "base_hooks", "namespace": "BASE" })),
        None,
    );
    let plan = hooks_plan(&metadata).unwrap();
    assert_eq!(
        plan.facets()
            .iter()
            .filter_map(|facet| facet.hooks.as_ref().map(|hooks| hooks.namespace.as_str()))
            .collect::<Vec<_>>(),
        ["LANGUAGE", "BASE"]
    );
}

/// A hooks crate named `krypto` is refused through the whole plan too.
#[test]
fn a_krypto_hooks_crate_is_refused_by_the_plan() {
    let metadata = hooks_metadata(
        Some(json!({ "crate": "krypto", "namespace": "MYHOOKS" })),
        None,
        None,
    );
    assert_eq!(
        hooks_plan(&metadata).unwrap_err().kind(),
        PlanningErrorKind::InvalidHooksMetadata
    );
}

#[test]
fn production_collector_emits_patch_sections_for_git_and_registry_krs_deps() {
    let language = "language 0.1.0 (path+file:///language)";
    let facade = "krs 0.1.0 (git+https://github.com/org/k-rust?rev=deadbeef#deadbeef)";
    let metadata = CargoMetadata::from_json(
        &serde_json::to_vec(&json!({
            "packages": [
                {
                    "id": language,
                    "name": "language",
                    "version": "0.1.0",
                    "source": null,
                    "manifest_path": "/language/Cargo.toml",
                    "metadata": {
                        "krs": {
                            "k-namespace": "ORG-EXAMPLE-GIT-PATCH",
                            "definitions": { "main": {} }
                        }
                    },
                    "dependencies": [{
                        "name": "krs",
                        "rename": "k",
                        "source": "git+https://github.com/org/k-rust?rev=deadbeef",
                        "kind": null
                    }],
                    "targets": [{ "name": "language", "kind": ["lib"], "crate_types": ["lib"] }]
                },
                {
                    "id": facade,
                    "name": "krs",
                    "version": "0.1.0",
                    "source": "git+https://github.com/org/k-rust?rev=deadbeef#deadbeef",
                    "manifest_path": "/cargo/git/krs/Cargo.toml",
                    "dependencies": [],
                    "targets": [{ "name": "krs", "kind": ["lib"], "crate_types": ["lib"] }]
                }
            ],
            "resolve": {
                "nodes": [
                    {
                        "id": language,
                        "features": [],
                        "dependencies": [facade],
                        "deps": [{ "name": "k", "pkg": facade, "dep_kinds": [{ "kind": null }] }]
                    },
                    { "id": facade, "features": ["default", "inventory"], "dependencies": [] }
                ]
            },
            "workspace_members": [language]
        }))
        .unwrap(),
    )
    .unwrap();
    let mut workspace_crates = BTreeMap::new();
    workspace_crates.insert(
        "krs".to_owned(),
        RuntimeCrate {
            manifest_path: PathBuf::from("/tool/krs/Cargo.toml"),
            version: "0.1.0".to_owned(),
        },
    );
    let plan = CollectorPlan::resolve_definition(
        &metadata,
        &DefinitionRequest {
            root: FacetSelector {
                package: PackageSelector::Name("language".to_owned()),
                definition: "main".to_owned(),
            },
            dependencies: Vec::new(),
            host_target: "x86_64-unknown-linux-gnu".to_owned(),
            cfg: Vec::new(),
        },
        CollectorRuntime {
            host_manifest: PathBuf::from("/tool/krs/Cargo.toml"),
            collector_manifest: PathBuf::from("/tool/krs-collector/Cargo.toml"),
            workspace_crates,
        },
    )
    .unwrap();

    let generated = GeneratedCollector::from_plan(&plan).unwrap();
    let manifest = String::from_utf8(generated.manifest).unwrap();
    let selection = String::from_utf8(generated.canonical_selection).unwrap();
    assert!(
        manifest.contains(
            "\n[patch.\"https://github.com/org/k-rust\"]\nkrs = { path = \"/tool/krs\" }\n"
        ),
        "{manifest}"
    );
    assert!(!selection.contains("/tool"), "{selection}");
}
