use crate::metadata::{CargoMetadata, MetadataNode, MetadataPackage, MetadataTarget};
use krs_collector::{IntLiterals, PackageContext, RawKProfile};
use krs_diagnostic::{Diagnostic, Location, ToDiagnostic, codes};
use krs_ir::HooksSettings;
use krs_syntax::keyword;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;
use std::path::{Path, PathBuf};

/// An exact Cargo package selector or a convenient, ambiguity-checked name.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub enum PackageSelector {
    /// Cargo's exact package ID from the same metadata snapshot.
    Id(String),
    /// A package name, accepted only when it identifies exactly one package.
    Name(String),
}

/// An explicitly selected definition facet in a Cargo package.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct FacetSelector {
    /// Package containing the facet.
    pub package: PackageSelector,
    /// Key below `package.metadata.krs.definitions`.
    pub definition: String,
}

impl FacetSelector {
    /// The facet `PACKAGE:FACET` names, as `--dependency` and a facet's `dependencies` key spell
    /// one: the Cargo package name before the last `:` and the facet name after it, both
    /// non-empty; `None` for another form.
    #[must_use]
    pub fn parse(value: &str) -> Option<Self> {
        let (package, definition) = value.rsplit_once(':')?;
        (!package.is_empty() && !definition.is_empty()).then(|| Self {
            package: PackageSelector::Name(package.to_owned()),
            definition: definition.to_owned(),
        })
    }
}

/// One rustc cfg passed to the selected semantics graph.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct KrsCfg {
    /// Rust cfg predicate name.
    pub key: String,
    /// Optional string value, such as `llvm` in `k_backend = "llvm"`.
    pub value: Option<String>,
}

impl KrsCfg {
    /// The cfg value `KEY` or `KEY=VALUE` names, as `--cfg` and a facet's `cfg` key spell one;
    /// `None` when `KEY` is not a Rust identifier.
    #[must_use]
    pub fn parse(value: &str) -> Option<Self> {
        let (key, value) = value
            .split_once('=')
            .map_or((value, None), |(key, value)| (key, Some(value.to_owned())));
        valid_identifier_segment(key).then(|| Self {
            key: key.to_owned(),
            value,
        })
    }
}

/// The composition a definition facet declares in its package's Cargo metadata
/// (`[package.metadata.krs.definitions.<facet>]`): the dependency facets (`dependencies`) and
/// the cfg values (`cfg`) the definition is composed with, each in the order written.
///
/// The composition is part of what the definition is (its rules and its configuration differ by
/// it), so it is stated with the definition, and a command reads it for each kind its command
/// line does not give ([`Self::or_given`]).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DeclaredComposition {
    /// `dependencies = ["PACKAGE:FACET", ..]`.
    pub dependencies: Vec<FacetSelector>,
    /// `cfg = ["KEY", "KEY=VALUE", ..]`.
    pub cfg: Vec<KrsCfg>,
}

impl DeclaredComposition {
    /// The composition the root facet `root` declares in `metadata`; empty for a key the facet
    /// does not write, and for a root that planning refuses (a package or a facet that does not
    /// exist), which planning reports.
    ///
    /// # Errors
    ///
    /// Returns [`PlanningErrorKind::InvalidDefinition`] for a key of another shape than a list
    /// of `PACKAGE:FACET` or `KEY[=VALUE]` strings, [`PlanningErrorKind::MissingPackage`],
    /// [`PlanningErrorKind::AmbiguousPackage`] or [`PlanningErrorKind::MissingDefinition`] for a
    /// declared dependency facet that does not exist, and
    /// [`PlanningErrorKind::UnreachableSelection`] for one outside the root package's resolved
    /// dependency closure; each names the manifest key.
    pub fn of(metadata: &CargoMetadata, root: &FacetSelector) -> Result<Self, PlanningError> {
        let Ok(package) = select_package(metadata, &root.package) else {
            return Ok(Self::default());
        };
        let Some(facet) = definition_facets(package)
            .and_then(|definitions| definitions.get(&root.definition))
            .and_then(Value::as_object)
        else {
            return Ok(Self::default());
        };
        let key = |name: &str| declaration_key(&root.definition, package, name);
        let entries = |name: &str, form: &str| -> Result<Vec<&str>, PlanningError> {
            let Some(value) = facet.get(name) else {
                return Ok(Vec::new());
            };
            value
                .as_array()
                .and_then(|entries| {
                    entries
                        .iter()
                        .map(Value::as_str)
                        .collect::<Option<Vec<_>>>()
                })
                .ok_or_else(|| {
                    PlanningError::new(
                        PlanningErrorKind::InvalidDefinition,
                        format!(
                            "{} is `{value}`; expected a list of {form} strings",
                            key(name)
                        ),
                    )
                })
        };

        let mut dependencies = Vec::new();
        let declared = entries("dependencies", "`PACKAGE:FACET`")?;
        if !declared.is_empty() {
            let packages = package_map(metadata)?;
            let nodes = node_map(metadata, &packages)?;
            let reachable = reachable_packages(&package.id, &nodes)?;
            let key = key("dependencies");
            for entry in declared {
                let (selector, dependency) = declared_dependency(metadata, entry, &key)?;
                if !reachable.contains(&dependency.id) {
                    return Err(PlanningError::new(
                        PlanningErrorKind::UnreachableSelection,
                        format!(
                            "{key} declares the dependency facet `{entry}`: package `{}` is not in package `{}`'s resolved dependency closure",
                            dependency.name, package.name
                        ),
                    ));
                }
                dependencies.push(selector);
            }
        }

        let cfg = entries("cfg", "`KEY` or `KEY=VALUE`")?
            .into_iter()
            .map(|entry| {
                KrsCfg::parse(entry).ok_or_else(|| {
                    PlanningError::new(
                        PlanningErrorKind::InvalidCfg,
                        format!(
                            "{} declares the cfg value `{entry}`, whose key is not a Rust identifier; a cfg value is written `KEY` or `KEY=VALUE`, as `--cfg` takes it",
                            key("cfg")
                        ),
                    )
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        validate_cfg(&cfg)?;
        Ok(Self { dependencies, cfg })
    }

    /// The composition of a command whose command line gives `dependencies` and `cfg`: for each
    /// of the two kinds, what the command line gives when it gives any, and the declaration
    /// otherwise. The command line replaces a kind whole; it does not add to the declaration.
    #[must_use]
    pub fn or_given(self, dependencies: &[FacetSelector], cfg: &[KrsCfg]) -> Self {
        Self {
            dependencies: if dependencies.is_empty() {
                self.dependencies
            } else {
                dependencies.to_vec()
            },
            cfg: if cfg.is_empty() {
                self.cfg
            } else {
                cfg.to_vec()
            },
        }
    }
}

/// The key `name` of the facet `facet` of `package`, as a refusal names it: the manifest key,
/// the package and its manifest.
fn declaration_key(facet: &str, package: &MetadataPackage, name: &str) -> String {
    format!(
        "`package.metadata.krs.definitions.{facet}.{name}` of package `{}` ({})",
        package.name, package.manifest_path
    )
}

/// What a facet that is composed with a definition to ask about it (an observer, or the facet of
/// a patterns package) adds to that definition's composition: the dependency facets the facet
/// `asking` declares ([`DeclaredComposition::of`]) that the composition of `definition` (its
/// root facet, with the dependency facets `dependencies` and the cfg values `cfg`) does not
/// hold, in the order written.
///
/// What the asking facet needs is its own statement, so it is read from its own table. It adds
/// to the composition it is compiled in and to nothing else: the definition the runs are made
/// on is planned from `definition`, `dependencies` and `cfg` alone, which this function only
/// reads. The asking facet's functions are evaluated at values that definition computed, so its
/// composition must give everything the definition states the meaning it has there. Two kinds
/// of addition would not, and are refused:
///
/// - a facet of a package in the definition's own dependency closure that the definition is
///   not composed with. Whether such a facet is composed is part of what the definition is (its
///   sources can name the package, and its rules, its program syntax and its emitted K differ
///   by the facet), so the composition would hold another definition than the one observed;
/// - a cfg value the definition is not composed with. A cfg value applies to every package of
///   a composition, so it would select other sources of the definition's own packages.
///
/// A facet of a package outside that closure is of a package no source of the definition can
/// name, as the asking facet's own package is: it joins the composition beside the asking
/// facet, and every package of the definition is collected with the facets and the cfg values
/// the definition has. A declared facet or cfg value the definition already holds, and the
/// definition's or the asking facet's own, add nothing.
///
/// # Errors
///
/// Returns the errors of [`DeclaredComposition::of`] for the asking facet's declaration,
/// [`PlanningErrorKind::InvalidDefinition`] for a facet of the first kind and
/// [`PlanningErrorKind::InvalidCfg`] for a cfg value; each names the asking facet's manifest
/// key and the key of the definition's facet that would state it instead.
pub(crate) fn declared_additions(
    metadata: &CargoMetadata,
    asking: &FacetSelector,
    definition: &FacetSelector,
    dependencies: &[FacetSelector],
    cfg: &[KrsCfg],
) -> Result<Vec<FacetSelector>, PlanningError> {
    let declared = DeclaredComposition::of(metadata, asking)?;
    if declared == DeclaredComposition::default() {
        return Ok(Vec::new());
    }
    let asking_package = select_package(metadata, &asking.package)?;
    let subject = select_package(metadata, &definition.package)?;
    let name = |facet: &FacetSelector, package: &MetadataPackage| {
        format!("{}:{}", package.name, facet.definition)
    };
    let stated_instead = |key: &str| {
        format!(
            "`package.metadata.krs.definitions.{}.{key}` in package `{}`'s Cargo.toml ({})",
            definition.definition, subject.name, subject.manifest_path
        )
    };
    let key = |key: &str| declaration_key(&asking.definition, asking_package, key);

    if let Some(value) = declared.cfg.iter().find(|value| !cfg.contains(value)) {
        let value = match &value.value {
            Some(given) => format!("{}={given}", value.key),
            None => value.key.clone(),
        };
        return Err(PlanningError::new(
            PlanningErrorKind::InvalidCfg,
            format!(
                "{} declares the cfg value `{value}`, which the definition `{}` it is composed with does not have: a cfg value applies to every package of a composition, so it would select other sources of that definition's packages than the definition's own runs use; a facet that asks about a definition adds dependency facets only. Declare the value in {}, where it is part of the definition, or remove it",
                key("cfg"),
                name(definition, subject),
                stated_instead("cfg")
            ),
        ));
    }

    let packages = package_map(metadata)?;
    let nodes = node_map(metadata, &packages)?;
    let closure = reachable_packages(&subject.id, &nodes)?;
    let mut held = vec![
        (subject.id.clone(), definition.definition.clone()),
        (asking_package.id.clone(), asking.definition.clone()),
    ];
    for dependency in dependencies {
        held.push((
            select_package(metadata, &dependency.package)?.id.clone(),
            dependency.definition.clone(),
        ));
    }
    let mut additions = Vec::new();
    for addition in declared.dependencies {
        let package = select_package(metadata, &addition.package)?;
        let facet = (package.id.clone(), addition.definition.clone());
        if held.contains(&facet) {
            continue;
        }
        if closure.contains(&package.id) {
            let entry = name(&addition, package);
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidDefinition,
                format!(
                    "{} declares the dependency facet `{entry}`, which the definition `{}` it is composed with does not have: package `{}` is in package `{}`'s resolved dependency closure, so whether its facet is composed is part of what that definition is, and composing it here would ask about another definition than the one the runs are made on; a facet that asks about a definition adds only facets of packages outside that definition's closure. Add `\"{entry}\"` to {}, where it is part of the definition, or remove it",
                    key("dependencies"),
                    name(definition, subject),
                    package.name,
                    subject.name,
                    stated_instead("dependencies")
                ),
            ));
        }
        held.push(facet);
        additions.push(addition);
    }
    Ok(additions)
}

/// The dependency facet the entry `entry` of the manifest key `key` (as a refusal names it)
/// declares, and its package in `metadata`.
///
/// # Errors
///
/// Refuses, naming `key` and the entry, an entry of another form than `PACKAGE:FACET`, a package
/// name that selects no package or several, and a facet the package does not declare, with the
/// facets it declares.
fn declared_dependency<'a>(
    metadata: &'a CargoMetadata,
    entry: &str,
    key: &str,
) -> Result<(FacetSelector, &'a MetadataPackage), PlanningError> {
    let refuse = |kind, why: String| {
        PlanningError::new(
            kind,
            format!("{key} declares the dependency facet `{entry}`: {why}"),
        )
    };
    let selector = FacetSelector::parse(entry).ok_or_else(|| {
        refuse(
            PlanningErrorKind::InvalidDefinition,
            "a dependency facet is written `PACKAGE:FACET`, as `--dependency` takes it".to_owned(),
        )
    })?;
    let package = select_package(metadata, &selector.package)
        .map_err(|error| refuse(error.kind(), error.to_string()))?;
    let facets = definition_facets(package)
        .map(|definitions| definitions.keys().collect::<Vec<_>>())
        .unwrap_or_default();
    if !facets.contains(&&selector.definition) {
        let available = match facets.as_slice() {
            [] => "it declares no definition facet".to_owned(),
            facets => format!(
                "its definition facets are {}",
                facets
                    .iter()
                    .map(|facet| format!("`{}:{facet}`", package.name))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        };
        return Err(refuse(
            PlanningErrorKind::MissingDefinition,
            format!(
                "package `{}` declares no KRS definition facet `{}`; {available}",
                package.name, selector.definition
            ),
        ));
    }
    Ok((selector, package))
}

/// The facet tables of `package` (`package.metadata.krs.definitions`), by facet name.
fn definition_facets(package: &MetadataPackage) -> Option<&serde_json::Map<String, Value>> {
    package.metadata.get("krs")?.get("definitions")?.as_object()
}

/// The generated program's single collector function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CollectorEntrypoint {
    /// Cargo package exporting the collector function.
    pub package: PackageSelector,
    /// Rust path below that package's generated dependency alias.
    ///
    /// For example, `vec!["collector".into(), "collect".into()]` generates
    /// `runtime_alias::collector::collect(...)`.
    pub function: Vec<String>,
}

/// Complete, explicit input to collector planning.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CollectorRequest {
    /// Root definition facet.
    pub root: FacetSelector,
    /// Dependency-only facets composed into the definition.
    pub dependencies: Vec<FacetSelector>,
    /// Runtime package and function called exactly once by generated `main`.
    pub entrypoint: CollectorEntrypoint,
    /// Host target triple used even when the eventual K target differs.
    pub host_target: String,
    /// KRS-owned rustc cfg predicates, applied to the entire Cargo graph.
    pub cfg: Vec<KrsCfg>,
}

/// Complete input to production collector planning.
///
/// Unlike [`CollectorRequest`], this request has no author-supplied runtime
/// entry point. The generated package owns collection and invokes the KRS host
/// and compiler APIs directly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DefinitionRequest {
    /// Root definition facet.
    pub root: FacetSelector,
    /// Dependency-only facets composed into the definition.
    pub dependencies: Vec<FacetSelector>,
    /// Host target triple used to execute the collector.
    pub host_target: String,
    /// KRS-owned rustc cfg predicates applied to the selected graph.
    pub cfg: Vec<KrsCfg>,
}

/// One workspace member crate of the installed KRS / `k-rust` Cargo workspace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeCrate {
    /// Path to the workspace member's `Cargo.toml`.
    pub manifest_path: PathBuf,
    /// Package version declared in that `Cargo.toml`.
    pub version: String,
}

/// Manifests for the collector's KRS runtime dependencies.
///
/// These paths are build-only inputs and are never included in the stable
/// descriptor protocol or canonical selection document.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CollectorRuntime {
    /// Manifest of the author-facing `krs` host crate.
    pub host_manifest: PathBuf,
    /// Manifest of the `krs-collector` crate.
    pub collector_manifest: PathBuf,
    /// Workspace member crates of the installed `k-rust` workspace, keyed by Cargo package name.
    pub workspace_crates: BTreeMap<String, RuntimeCrate>,
}

impl CollectorRuntime {
    /// Returns the manifest path for `package_name` if it belongs to the installed KRS workspace.
    #[must_use]
    pub(crate) fn crate_manifest(&self, package_name: &str) -> Option<&Path> {
        if let Some(entry) = self.workspace_crates.get(package_name) {
            return Some(entry.manifest_path.as_path());
        }
        match package_name {
            "krs" => Some(self.host_manifest.as_path()),
            "krs-collector" => Some(self.collector_manifest.as_path()),
            _ => None,
        }
    }

    /// Whether `package_name` belongs to the installed KRS workspace.
    #[must_use]
    pub(crate) fn contains_crate(&self, package_name: &str) -> bool {
        self.crate_manifest(package_name).is_some()
    }
}

/// Normalized Cargo `[patch.<key>]` table header.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum PatchKey {
    /// `[patch.crates-io]`
    CratesIo,
    /// `[patch."<url>"]`
    Url(String),
}

/// Computed `[patch.*]` tables redirecting external references to `k-rust` workspace crates onto
/// the installed KRS tool's local checkout.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct RuntimePatches {
    /// Map from normalized `[patch.<key>]` table header to `(package_name -> local_crate_dir)`.
    pub(crate) tables: BTreeMap<PatchKey, BTreeMap<String, PathBuf>>,
}

impl RuntimePatches {
    #[must_use]
    pub(crate) fn is_empty(&self) -> bool {
        self.tables.values().all(BTreeMap::is_empty)
    }

    pub(crate) fn patched_crate_names(&self) -> impl Iterator<Item = &str> {
        self.tables
            .values()
            .flat_map(|entries| entries.keys().map(String::as_str))
    }
}

/// How the generated production collector enumerates host descriptors.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum RegistrationMode {
    /// Linker-section registration through the `krs` `inventory` feature.
    #[default]
    Inventory,
    /// Generated crate-root `__KRS_REGISTRATIONS` tables, one per semantics
    /// package, with the `krs` `inventory` feature disabled.
    Explicit,
}

/// A selected and validated KRS definition facet.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedFacet {
    /// Whether this is the selected root facet rather than a composed dependency facet.
    pub is_root: bool,
    /// Immutable semantic namespace from `package.metadata.krs.k-namespace`.
    pub k_namespace: String,
    /// Cargo package name.
    pub package_name: String,
    /// Cargo package version.
    pub package_version: String,
    /// Path-free logical Cargo source identity.
    pub cargo_source: String,
    /// Definition facet name.
    pub definition: String,
    /// Module supplying program-syntax integer literals
    /// (`package.metadata.krs.int-literals`).
    pub int_literals: IntLiterals,
    /// Whether quoted hooks and `raw_k!` are allowed
    /// (`package.metadata.krs.allow-raw-k`).
    pub allow_raw_k: bool,
    /// Raw K profile (`package.metadata.krs.profile`).
    pub profile: RawKProfile,
    /// Generated Cargo dependency alias.
    pub dependency_alias: String,
    /// Cargo's actual selected library target and `module_path!()` crate root.
    pub crate_root: String,
    /// The crate name the root package's library sources give this package, where the root
    /// depends on it directly as a normal dependency (a dev- or build-dependency's name is not
    /// in the library's scope); `None` for the root and for a package it reaches only through
    /// another.
    pub root_crate_name: Option<String>,
    /// The package's hooks crate (`package.metadata.krs.hooks`), whose `#[k::hook_fn]`
    /// functions its productions name by path; `None` for a package without one.
    pub hooks: Option<ResolvedHooks>,
    /// Shared helper module paths declared on this facet (`helper-modules = [...]`).
    pub helper_modules: BTreeSet<Vec<String>>,
    /// Function paths explicitly kept in the reachability root set (`keep = [...]`).
    pub keep: BTreeSet<String>,
    pub(crate) cargo_package_id: String,
    pub(crate) manifest_path: PathBuf,
    /// The selected library target's root source file (`src_path`).
    pub(crate) crate_root_path: PathBuf,
}

/// A semantics package's hooks crate: its `package.metadata.krs.hooks` settings and the Cargo
/// package the crate name resolves to among the package's normal dependencies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedHooks {
    /// The crate name by which the semantics library depends on the hooks crate (`crate`).
    pub crate_name: String,
    /// The hook namespace of the crate's entries (`namespace`): a production's hook is
    /// `namespace.name`.
    pub namespace: String,
    /// The hooks crate's Cargo package name.
    pub package_name: String,
    /// The hooks crate's Cargo package version.
    pub package_version: String,
    pub(crate) cargo_package_id: String,
    pub(crate) manifest_path: PathBuf,
    /// The crate name of the hooks package's library target, its own name for itself: the
    /// first segment of each entry's `rust_path` (`module_path!()`), by which the hook module's
    /// wrapper depends on it.
    pub(crate) library_name: String,
    /// The manifest of the `krs-hooks` package the hooks crate depends on, whose
    /// `module::HookModuleFn` its `#[k::hook_fn]` markers implement; the hook module's wrapper
    /// depends on that same package. `None` when the hooks crate has no such dependency (it then
    /// has no `#[k::hook_fn]`, and building its module is refused).
    pub(crate) krs_hooks_manifest: Option<PathBuf>,
}

/// One package in the root package's resolved Cargo closure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedPackage {
    /// Cargo package name.
    pub name: String,
    /// Cargo package version.
    pub version: String,
    /// Path-free logical Cargo source identity.
    pub cargo_source: String,
    /// Activated Cargo feature names.
    pub features: BTreeSet<String>,
    /// Whether this package contributes an explicitly selected semantics facet.
    pub semantics: bool,
    pub(crate) cargo_package_id: String,
    pub(crate) manifest_path: PathBuf,
    pub(crate) dependency_ids: BTreeSet<String>,
}

/// A deterministic, validated collector build plan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CollectorPlan {
    /// Root facet followed by dependency facets in canonical order.
    facets: Vec<ResolvedFacet>,
    /// Root package dependency closure in deterministic dependency order.
    package_closure: Vec<ResolvedPackage>,
    /// Host target triple.
    host_target: String,
    /// KRS cfg inputs.
    cfg: BTreeSet<KrsCfg>,
    pub(crate) dependencies: Vec<GeneratedDependency>,
    pub(crate) kind: CollectorKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CollectorKind {
    EntryPoint {
        alias: EntryAlias,
        function: Vec<String>,
    },
    Production {
        runtime: CollectorRuntime,
        registration: RegistrationMode,
        patches: RuntimePatches,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct EntryAlias(String);

impl EntryAlias {
    fn new(alias: String) -> Result<Self, PlanningError> {
        if !valid_identifier_segment(&alias) {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidEntrypoint,
                "collector entry package has an invalid generated alias",
            ));
        }
        Ok(Self(alias))
    }

    pub(crate) fn as_str(&self) -> &str {
        &self.0
    }
}

struct ResolvedSelection {
    facets: Vec<ResolvedFacet>,
    package_closure: Vec<ResolvedPackage>,
    host_target: String,
    cfg: BTreeSet<KrsCfg>,
    dependencies: Vec<GeneratedDependency>,
    extra_alias: Option<String>,
}

impl ResolvedSelection {
    fn into_plan(self, kind: CollectorKind) -> CollectorPlan {
        CollectorPlan {
            facets: self.facets,
            package_closure: self.package_closure,
            host_target: self.host_target,
            cfg: self.cfg,
            dependencies: self.dependencies,
            kind,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct GeneratedDependency {
    pub alias: String,
    pub package_name: String,
    pub manifest_path: PathBuf,
    pub features: BTreeSet<String>,
    pub semantics: bool,
}

impl CollectorPlan {
    /// Validate and resolve a request against one Cargo metadata snapshot.
    ///
    /// # Errors
    ///
    /// Returns a typed [`PlanningError`] for incomplete or inconsistent Cargo
    /// metadata, missing or ambiguous selections, invalid facet metadata,
    /// unreachable dependency selections, or unsafe host/cfg/function inputs.
    pub fn resolve(
        metadata: &CargoMetadata,
        request: &CollectorRequest,
    ) -> Result<Self, PlanningError> {
        validate_rust_path(&request.entrypoint.function)?;
        let selection = Self::resolve_selection(
            metadata,
            &request.root,
            &request.dependencies,
            &request.host_target,
            &request.cfg,
            Some(&request.entrypoint.package),
        )?;
        let alias = selection.extra_alias.clone().ok_or_else(|| {
            PlanningError::new(
                PlanningErrorKind::InvalidEntrypoint,
                "collector entry package has no generated alias",
            )
        })?;
        let alias = EntryAlias::new(alias)?;
        let plan = selection.into_plan(CollectorKind::EntryPoint {
            alias,
            function: request.entrypoint.function.clone(),
        });
        plan.package_contexts()?;
        Ok(plan)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Selection resolution validates and joins the complete Cargo package and facet graph."
    )]
    fn resolve_selection(
        metadata: &CargoMetadata,
        root: &FacetSelector,
        dependencies: &[FacetSelector],
        host_target: &str,
        cfg: &[KrsCfg],
        extra_direct_package: Option<&PackageSelector>,
    ) -> Result<ResolvedSelection, PlanningError> {
        validate_host_target(host_target)?;
        validate_cfg(cfg)?;

        let packages = package_map(metadata)?;
        let nodes = node_map(metadata, &packages)?;
        let workspace_members = metadata
            .workspace_members
            .iter()
            .map(String::as_str)
            .collect::<BTreeSet<_>>();
        let root_package = select_package(metadata, &root.package)?;
        let reachable = reachable_packages(&root_package.id, &nodes)?;

        let mut selections = Vec::with_capacity(1 + dependencies.len());
        selections.push((root, true));
        selections.extend(dependencies.iter().map(|selection| (selection, false)));

        let mut facet_records = Vec::new();
        for (selection, is_root) in selections {
            let package = select_package(metadata, &selection.package)?;
            if !reachable.contains(&package.id) {
                return Err(PlanningError::new(
                    PlanningErrorKind::UnreachableSelection,
                    format!(
                        "selected package `{}` is not in root package `{}`'s resolved dependency closure",
                        package.name, root_package.name
                    ),
                ));
            }
            facet_records.push(resolve_facet(package, &selection.definition, is_root)?);
        }

        facet_records.sort_by(|left, right| left.sort_key().cmp(&right.sort_key()));
        facet_records.dedup_by(|left, right| {
            left.package.id == right.package.id && left.definition == right.definition
        });
        ensure_unique_namespaces(&facet_records)?;
        ensure_unique_package_names(&facet_records)?;

        let extra_package = extra_direct_package
            .map(|selector| select_package(metadata, selector))
            .transpose()?;
        if let Some(package) = extra_package
            && !reachable.contains(&package.id)
        {
            return Err(PlanningError::new(
                PlanningErrorKind::UnreachableEntrypoint,
                format!(
                    "collector entry package `{}` is not in root package `{}`'s resolved dependency closure",
                    package.name, root_package.name
                ),
            ));
        }

        let semantic_ids: BTreeSet<_> = facet_records
            .iter()
            .map(|facet| facet.package.id.as_str())
            .collect();
        let direct_ids: BTreeSet<_> = semantic_ids
            .iter()
            .copied()
            .chain(extra_package.map(|package| package.id.as_str()))
            .collect();
        let aliases = allocate_aliases(
            direct_ids
                .iter()
                .map(|id| packages[*id])
                .collect::<Vec<_>>(),
        );

        ensure_unique_hook_namespaces(&facet_records)?;
        let mut facets = Vec::with_capacity(facet_records.len());
        for facet in &facet_records {
            let library_target = selected_library_target(facet.package)?;
            let hooks = facet
                .hooks
                .as_ref()
                .map(|hooks| {
                    resolve_hooks_crate(hooks, facet.package, &nodes, &packages, &semantic_ids)
                })
                .transpose()?;
            facets.push(ResolvedFacet {
                is_root: facet.is_root,
                k_namespace: facet.k_namespace.clone(),
                package_name: facet.package.name.clone(),
                package_version: facet.package.version.clone(),
                cargo_source: logical_cargo_source(facet.package, &workspace_members),
                definition: facet.definition.clone(),
                int_literals: facet.int_literals,
                allow_raw_k: facet.allow_raw_k,
                profile: facet.profile,
                dependency_alias: aliases[&facet.package.id].clone(),
                crate_root: library_target.name.clone(),
                root_crate_name: nodes[root_package.id.as_str()]
                    .deps
                    .iter()
                    .find(|dependency| dependency.pkg == facet.package.id && dependency.is_normal())
                    .map(|dependency| dependency.name.clone()),
                hooks,
                helper_modules: facet.helper_modules.clone(),
                keep: facet.keep.clone(),
                cargo_package_id: facet.package.id.clone(),
                manifest_path: PathBuf::from(&facet.package.manifest_path),
                crate_root_path: library_target.src_path.as_ref().map_or_else(
                    || {
                        Path::new(&facet.package.manifest_path)
                            .parent()
                            .unwrap_or(Path::new("."))
                            .join("src/lib.rs")
                    },
                    PathBuf::from,
                ),
            });
        }
        facets.sort_by(|left, right| facet_key(left).cmp(&facet_key(right)));

        let closure_ids = dependency_order(&root_package.id, &nodes, &packages)?;
        let extra_id = extra_package.map(|package| package.id.as_str());
        let scoped_features =
            closure_features(&root_package.id, extra_id, &closure_ids, &packages, &nodes);
        let package_closure = closure_ids
            .iter()
            .map(|id| {
                let package = packages[id.as_str()];
                let node = nodes[id.as_str()];
                let features = scoped_features.get(id.as_str()).cloned().unwrap_or_else(|| {
                    node.features.iter().cloned().collect()
                });
                ResolvedPackage {
                    name: package.name.clone(),
                    version: package.version.clone(),
                    cargo_source: logical_cargo_source(package, &workspace_members),
                    features,
                    semantics: semantic_ids.contains(id.as_str()),
                    cargo_package_id: id.clone(),
                    manifest_path: PathBuf::from(&package.manifest_path),
                    dependency_ids: node.dependencies.iter().cloned().collect(),
                }
            })
            .collect::<Vec<_>>();

        let mut dependencies = direct_ids
            .iter()
            .map(|id| {
                let package = packages[*id];
                let node = nodes[*id];
                let features = scoped_features.get(*id).cloned().unwrap_or_else(|| {
                    node.features.iter().cloned().collect()
                });
                GeneratedDependency {
                    alias: aliases[*id].clone(),
                    package_name: package.name.clone(),
                    manifest_path: PathBuf::from(&package.manifest_path),
                    features,
                    semantics: semantic_ids.contains(*id),
                }
            })
            .collect::<Vec<_>>();
        dependencies.sort_by(|left, right| left.alias.cmp(&right.alias));

        Ok(ResolvedSelection {
            facets,
            package_closure,
            host_target: host_target.to_owned(),
            cfg: cfg.iter().cloned().collect(),
            dependencies,
            extra_alias: extra_package.map(|package| aliases[&package.id].clone()),
        })
    }

    /// Resolve a production collector request.
    ///
    /// The runtime manifests identify infrastructure owned by the installed
    /// KRS tool, not functions or packages supplied by the authored language.
    /// Generated collection calls the KRS host and compiler APIs directly.
    ///
    /// # Errors
    ///
    /// Returns the same selection errors as [`Self::resolve`], or
    /// [`PlanningErrorKind::InvalidCollectorRuntime`] when a runtime manifest
    /// is not a `Cargo.toml` path with a parent directory.
    pub fn resolve_definition(
        metadata: &CargoMetadata,
        request: &DefinitionRequest,
        runtime: CollectorRuntime,
    ) -> Result<Self, PlanningError> {
        validate_runtime_manifest(&runtime.host_manifest, "krs")?;
        validate_runtime_manifest(&runtime.collector_manifest, "krs-collector")?;
        let selection = Self::resolve_selection(
            metadata,
            &request.root,
            &request.dependencies,
            &request.host_target,
            &request.cfg,
            None,
        )?;
        let roots: Vec<&str> = selection
            .facets
            .iter()
            .map(|facet| facet.cargo_package_id.as_str())
            .collect();
        let patches = extract_runtime_patches(metadata, &roots, &runtime, "krs")?;
        let plan = selection.into_plan(CollectorKind::Production {
            runtime,
            registration: RegistrationMode::Inventory,
            patches,
        });
        plan.package_contexts()?;
        Ok(plan)
    }

    /// Switch a production plan to explicit registration tables.
    ///
    /// The generated collector then disables the `krs` `inventory` feature
    /// and reads each semantics package's crate-root `__KRS_REGISTRATIONS`
    /// table. This is build tooling for targets without linker-section
    /// registration and for the native parity gate, not an author-facing
    /// mode.
    ///
    /// # Errors
    ///
    /// Returns [`PlanningErrorKind::InvalidRegistrationMode`] for a
    /// non-production plan, [`PlanningErrorKind::InventoryFeatureActive`] when
    /// the resolved `krs` package has `inventory` enabled (Cargo feature
    /// unification cannot disable it from the collector), and
    /// [`PlanningErrorKind::UnregisteredKrsDependent`] when a package that
    /// depends on `krs` is not a selected semantics package, because its
    /// descriptors would silently disappear rather than fail collection.
    pub fn with_explicit_registration(mut self) -> Result<Self, PlanningError> {
        if !self.is_production() {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidRegistrationMode,
                "explicit registration requires a production collector plan",
            ));
        }
        let facade_ids = self
            .package_closure
            .iter()
            .filter(|package| package.name == "krs")
            .map(|package| package.cargo_package_id.as_str())
            .collect::<BTreeSet<_>>();
        if let Some(facade) = self.package_closure.iter().find(|package| {
            facade_ids.contains(package.cargo_package_id.as_str())
                && package
                    .features
                    .iter()
                    .any(|feature| feature == "inventory")
        }) {
            return Err(PlanningError::new(
                PlanningErrorKind::InventoryFeatureActive,
                format!(
                    "explicit registration requires the `inventory` feature of `krs {}` to be disabled; depend on it with `default-features = false`",
                    facade.version
                ),
            ));
        }
        if let Some(dependent) = self.package_closure.iter().find(|package| {
            !package.semantics
                && !facade_ids.contains(package.cargo_package_id.as_str())
                && package
                    .dependency_ids
                    .iter()
                    .any(|dependency| facade_ids.contains(dependency.as_str()))
        }) {
            return Err(PlanningError::new(
                PlanningErrorKind::UnregisteredKrsDependent,
                format!(
                    "package `{} {}` depends on `krs` but is not a selected semantics package; explicit registration would omit its descriptors",
                    dependent.name, dependent.version
                ),
            ));
        }
        if let CollectorKind::Production { registration, .. } = &mut self.kind {
            *registration = RegistrationMode::Explicit;
        }
        Ok(self)
    }

    /// The descriptor registration mechanism of the generated collector.
    /// Entry-point collectors do not use registration and report inventory mode.
    #[must_use]
    pub const fn registration(&self) -> RegistrationMode {
        match &self.kind {
            CollectorKind::EntryPoint { .. } => RegistrationMode::Inventory,
            CollectorKind::Production { registration, .. } => *registration,
        }
    }

    /// Whether this plan uses KRS-owned production collection.
    #[must_use]
    pub const fn is_production(&self) -> bool {
        matches!(self.kind, CollectorKind::Production { .. })
    }

    /// The installed KRS runtime metadata for a production plan.
    #[must_use]
    pub(crate) const fn runtime(&self) -> Option<&CollectorRuntime> {
        match &self.kind {
            CollectorKind::EntryPoint { .. } => None,
            CollectorKind::Production { runtime, .. } => Some(runtime),
        }
    }

    /// The stable identity of the root facet's package, by which its descriptors are collected:
    /// the composition's root, whose module the definition's main module is.
    #[must_use]
    pub fn root_package(&self) -> Option<krs_ir::PackageId> {
        let root = self.facets.iter().find(|facet| facet.is_root)?;
        krs_ir::PackageId::new(
            &root.k_namespace,
            &root.package_name,
            &root.package_version,
            &root.cargo_source,
        )
        .ok()
    }

    /// The reachability-pruning policy declared by this plan's root facet (`helper-modules` and
    /// `keep`).
    #[must_use]
    pub fn pruning_policy(&self) -> krs_compiler::PruningPolicy {
        self.facets
            .iter()
            .find(|facet| facet.is_root)
            .map(|root| krs_compiler::PruningPolicy {
                helper_modules: root.helper_modules.clone(),
                keep: root.keep.clone(),
            })
            .unwrap_or_default()
    }

    /// Selected definition facets in canonical order.
    #[must_use]
    pub fn facets(&self) -> &[ResolvedFacet] {
        &self.facets
    }

    /// Root package dependency closure in deterministic dependency order.
    #[must_use]
    pub fn package_closure(&self) -> &[ResolvedPackage] {
        &self.package_closure
    }

    /// Host target triple used to execute the collector.
    #[must_use]
    pub fn host_target(&self) -> &str {
        &self.host_target
    }

    /// KRS cfg inputs in canonical order.
    #[must_use]
    pub fn cfg(&self) -> &BTreeSet<KrsCfg> {
        &self.cfg
    }

    pub(crate) fn context_facets(&self) -> impl Iterator<Item = &ResolvedFacet> {
        let mut seen = BTreeSet::new();
        self.facets
            .iter()
            .filter(move |facet| seen.insert((&facet.cargo_package_id, &facet.k_namespace)))
    }

    /// Canonical, path-free JSON selection data.
    ///
    /// This is suitable for hashing, diagnostics, and protocol-adjacent tests.
    /// Absolute manifest paths remain confined to generated Cargo build files.
    /// Schema 2 adds the semantic `crate-root` selected from Cargo target
    /// metadata; readers must not interpret schema 1 bytes as carrying that
    /// identity component. Schema 3 removes the `root` and `syntax-root` facet
    /// keys and adds the package's `int-literals` setting. A facet whose package
    /// has a hooks crate carries a `hooks` key (its `crate` and `namespace`
    /// settings and the hooks package's name and version); the key is omitted
    /// for a package without one, so a selection without hooks has the bytes it
    /// had before the key existed, and schema 3 is kept.
    ///
    /// # Errors
    ///
    /// Returns the underlying JSON error if serialization fails.
    #[must_use = "canonical selection bytes must be consumed or persisted"]
    pub fn canonical_selection_json(&self) -> Result<Vec<u8>, serde_json::Error> {
        let document = CanonicalSelection {
            schema: 3,
            facets: self
                .facets
                .iter()
                .map(|facet| CanonicalFacet {
                    role: if facet.is_root { "root" } else { "dependency" },
                    k_namespace: &facet.k_namespace,
                    package: &facet.package_name,
                    version: &facet.package_version,
                    cargo_source: &facet.cargo_source,
                    crate_root: &facet.crate_root,
                    definition: &facet.definition,
                    int_literals: facet.int_literals.as_str(),
                    allow_raw_k: facet.allow_raw_k,
                    profile: (facet.profile != RawKProfile::Standard)
                        .then_some(facet.profile.as_str()),
                    hooks: facet.hooks.as_ref().map(|hooks| CanonicalHooks {
                        crate_name: &hooks.crate_name,
                        namespace: &hooks.namespace,
                        package: &hooks.package_name,
                        version: &hooks.package_version,
                    }),
                    helper_modules: facet
                        .helper_modules
                        .iter()
                        .map(|path| path.join("::"))
                        .collect(),
                    keep: &facet.keep,
                    features: self.features_for(&facet.cargo_package_id),
                })
                .collect(),
            cfg: &self.cfg,
        };
        let mut bytes = serde_json::to_vec_pretty(&document)?;
        bytes.push(b'\n');
        Ok(bytes)
    }

    /// Constructs compiler collection contexts in canonical facet order.
    ///
    /// Multiple facets selected from one Cargo package and immutable K
    /// namespace share one context. The first facet in canonical order emits
    /// it, preventing duplicate compiler contexts while retaining every facet
    /// in [`Self::facets`] and canonical selection data.
    ///
    /// # Errors
    ///
    /// Returns [`PlanningError`] if stored Cargo identity, target, or manifest
    /// data does not satisfy [`PackageContext`] validation. A plan returned by
    /// [`Self::resolve`] or [`Self::resolve_definition`] has already passed
    /// this validation.
    pub fn package_contexts(&self) -> Result<Vec<PackageContext>, PlanningError> {
        let mut contexts = Vec::new();
        for facet in self.context_facets() {
            let context = PackageContext::new(
                &facet.k_namespace,
                &facet.package_name,
                &facet.package_version,
                &facet.cargo_source,
                &facet.crate_root,
                &facet.manifest_path,
            )
            .map_err(|error| {
                PlanningError::new(
                    PlanningErrorKind::InvalidPackageContext,
                    format!(
                        "selected semantics package `{}` has invalid compiler context: {error}",
                        facet.package_name
                    ),
                )
            })?
            .with_int_literals(facet.int_literals)
            .with_raw_k(facet.allow_raw_k, facet.profile);
            let context = match &facet.hooks {
                Some(hooks) => context.with_hooks(
                    &hooks.crate_name,
                    &hooks.namespace,
                    &hooks.package_name,
                    &hooks.package_version,
                    &hooks.manifest_path,
                ),
                None => context,
            };
            contexts.push(context);
        }
        Ok(contexts)
    }

    fn features_for(&self, package_id: &str) -> BTreeSet<&String> {
        self.package_closure
            .iter()
            .find(|package| package.cargo_package_id == package_id)
            .map_or_else(BTreeSet::new, |package| package.features.iter().collect())
    }
}

#[derive(Serialize)]
struct CanonicalSelection<'a> {
    schema: u32,
    facets: Vec<CanonicalFacet<'a>>,
    cfg: &'a BTreeSet<KrsCfg>,
}

#[derive(Serialize)]
struct CanonicalFacet<'a> {
    role: &'static str,
    #[serde(rename = "k-namespace")]
    k_namespace: &'a str,
    package: &'a str,
    version: &'a str,
    #[serde(rename = "cargo-source")]
    cargo_source: &'a str,
    #[serde(rename = "crate-root")]
    crate_root: &'a str,
    definition: &'a str,
    #[serde(rename = "int-literals")]
    int_literals: &'a str,
    #[serde(rename = "allow-raw-k", skip_serializing_if = "std::ops::Not::not")]
    allow_raw_k: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    profile: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    hooks: Option<CanonicalHooks<'a>>,
    #[serde(rename = "helper-modules", skip_serializing_if = "BTreeSet::is_empty")]
    helper_modules: BTreeSet<String>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    keep: &'a BTreeSet<String>,
    features: BTreeSet<&'a String>,
}

#[derive(Serialize)]
struct CanonicalHooks<'a> {
    #[serde(rename = "crate")]
    crate_name: &'a str,
    namespace: &'a str,
    package: &'a str,
    version: &'a str,
}

struct FacetRecord<'a> {
    package: &'a MetadataPackage,
    k_namespace: String,
    definition: String,
    int_literals: IntLiterals,
    allow_raw_k: bool,
    profile: RawKProfile,
    /// The package's `hooks` settings, before the crate name is resolved to a package.
    hooks: Option<HooksSettings>,
    helper_modules: BTreeSet<Vec<String>>,
    keep: BTreeSet<String>,
    is_root: bool,
}

impl FacetRecord<'_> {
    fn sort_key(&self) -> (&str, bool, &str, &str, &str) {
        (
            &self.k_namespace,
            !self.is_root,
            &self.package.name,
            &self.package.version,
            &self.definition,
        )
    }
}

fn facet_key(facet: &ResolvedFacet) -> (bool, &str, &str, &str, &str) {
    (
        !facet.is_root,
        &facet.k_namespace,
        &facet.package_name,
        &facet.package_version,
        &facet.definition,
    )
}

fn package_map(
    metadata: &CargoMetadata,
) -> Result<BTreeMap<&str, &MetadataPackage>, PlanningError> {
    let mut packages = BTreeMap::new();
    for package in &metadata.packages {
        if packages.insert(package.id.as_str(), package).is_some() {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidMetadata,
                format!("Cargo metadata repeats package ID `{}`", package.id),
            ));
        }
    }
    Ok(packages)
}

fn node_map<'a>(
    metadata: &'a CargoMetadata,
    packages: &BTreeMap<&str, &MetadataPackage>,
) -> Result<BTreeMap<&'a str, &'a MetadataNode>, PlanningError> {
    let resolve = metadata.resolve.as_ref().ok_or_else(|| {
        PlanningError::new(
            PlanningErrorKind::MissingResolveGraph,
            "Cargo metadata did not include a resolve graph; do not use `--no-deps`",
        )
    })?;
    let mut nodes = BTreeMap::new();
    for node in &resolve.nodes {
        if !packages.contains_key(node.id.as_str()) {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidMetadata,
                format!("resolve node `{}` has no corresponding package", node.id),
            ));
        }
        if nodes.insert(node.id.as_str(), node).is_some() {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidMetadata,
                format!("Cargo metadata repeats resolve node `{}`", node.id),
            ));
        }
    }
    for package_id in packages.keys() {
        if !nodes.contains_key(package_id) {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidMetadata,
                format!("package `{package_id}` has no resolve node"),
            ));
        }
    }
    Ok(nodes)
}

fn select_package<'a>(
    metadata: &'a CargoMetadata,
    selector: &PackageSelector,
) -> Result<&'a MetadataPackage, PlanningError> {
    match selector {
        PackageSelector::Id(id) => metadata
            .packages
            .iter()
            .find(|package| package.id == *id)
            .ok_or_else(|| {
                PlanningError::new(
                    PlanningErrorKind::MissingPackage,
                    format!("Cargo metadata contains no package with ID `{id}`"),
                )
            }),
        PackageSelector::Name(name) => {
            let matches = metadata
                .packages
                .iter()
                .filter(|package| package.name == *name)
                .collect::<Vec<_>>();
            match matches.as_slice() {
                [] => Err(PlanningError::new(
                    PlanningErrorKind::MissingPackage,
                    format!("Cargo metadata contains no package named `{name}`"),
                )),
                [package] => Ok(*package),
                _ => Err(PlanningError::new(
                    PlanningErrorKind::AmbiguousPackage,
                    format!(
                        "package name `{name}` matches {} resolved packages; select an exact Cargo package ID",
                        matches.len()
                    ),
                )),
            }
        }
    }
}

fn resolve_facet<'a>(
    package: &'a MetadataPackage,
    definition: &str,
    is_root: bool,
) -> Result<FacetRecord<'a>, PlanningError> {
    let krs = package
        .metadata
        .get("krs")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            PlanningError::new(
                PlanningErrorKind::MissingKrsMetadata,
                format!(
                    "package `{}` has no `package.metadata.krs` table",
                    package.name
                ),
            )
        })?;
    let namespace = krs
        .get("k-namespace")
        .and_then(Value::as_str)
        .filter(|value| !value.is_empty())
        .ok_or_else(|| {
            PlanningError::new(
                PlanningErrorKind::MissingNamespace,
                format!(
                    "package `{}` has no non-empty KRS `k-namespace`",
                    package.name
                ),
            )
        })?;
    let definitions = krs
        .get("definitions")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            PlanningError::new(
                PlanningErrorKind::MissingDefinition,
                format!("package `{}` declares no KRS definitions", package.name),
            )
        })?;
    let facet = definitions
        .get(definition)
        .and_then(Value::as_object)
        .ok_or_else(|| {
            PlanningError::new(
                PlanningErrorKind::MissingDefinition,
                format!(
                    "package `{}` declares no KRS definition facet `{definition}`",
                    package.name
                ),
            )
        })?;
    for removed in ["root", "syntax-root"] {
        if facet.contains_key(removed) {
            return Err(PlanningError::new(
                PlanningErrorKind::RemovedFacetKey,
                format!(
                    "package `{}` definition `{definition}` sets `{removed}`: the key was removed; program syntax is now `pub` minus `internal`",
                    package.name
                ),
            ));
        }
    }
    let int_literals = match krs.get("int-literals") {
        None => IntLiterals::default(),
        Some(value) => value
            .as_str()
            .and_then(IntLiterals::from_metadata)
            .ok_or_else(|| {
                PlanningError::new(
                    PlanningErrorKind::InvalidIntLiterals,
                    format!(
                        "package `{}` sets `int-literals = {value}`; expected \"signed\" (the default, INT-SYNTAX) or \"unsigned\" (UNSIGNED-INT-SYNTAX)",
                        package.name
                    ),
                )
            })?,
    };

    let (allow_raw_k, profile) = raw_k_metadata(krs, package)?;
    let hooks = hooks_metadata(krs, package)?;
    let (helper_modules, keep) = pruning_metadata(facet, definition, package)?;

    Ok(FacetRecord {
        package,
        k_namespace: namespace.to_owned(),
        definition: definition.to_owned(),
        int_literals,
        allow_raw_k,
        profile,
        hooks,
        helper_modules,
        keep,
        is_root,
    })
}

fn pruning_metadata(
    facet: &serde_json::Map<String, Value>,
    definition: &str,
    package: &MetadataPackage,
) -> Result<(BTreeSet<Vec<String>>, BTreeSet<String>), PlanningError> {
    let string_list = |name: &str, form: &str| -> Result<Vec<&str>, PlanningError> {
        let Some(value) = facet.get(name) else {
            return Ok(Vec::new());
        };
        value
            .as_array()
            .and_then(|entries| {
                entries
                    .iter()
                    .map(Value::as_str)
                    .collect::<Option<Vec<_>>>()
            })
            .ok_or_else(|| {
                PlanningError::new(
                    PlanningErrorKind::InvalidDefinition,
                    format!(
                        "{} is `{value}`; expected a list of {form} strings",
                        declaration_key(definition, package, name)
                    ),
                )
            })
    };

    let mut helper_modules = BTreeSet::new();
    for entry in string_list("helper-modules", "Rust module path")? {
        let segments = entry.split("::").collect::<Vec<_>>();
        if segments.is_empty()
            || segments.first() == Some(&"crate")
            || !segments
                .iter()
                .all(|segment| valid_identifier_segment(segment))
        {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidDefinition,
                format!(
                    "{} lists `{entry}`, which is not a crate-relative Rust module path (write e.g. `reference` or `helpers::util` without `crate::`)",
                    declaration_key(definition, package, "helper-modules")
                ),
            ));
        }
        helper_modules.insert(segments.into_iter().map(str::to_owned).collect());
    }

    let mut keep = BTreeSet::new();
    for entry in string_list("keep", "Rust function path")? {
        let tail = entry.strip_prefix("crate::").unwrap_or(entry);
        let segments = tail.split("::").collect::<Vec<_>>();
        if segments.is_empty()
            || !segments
                .iter()
                .all(|segment| valid_identifier_segment(segment))
        {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidDefinition,
                format!(
                    "{} lists `{entry}`, which is not a valid Rust path",
                    declaration_key(definition, package, "keep")
                ),
            ));
        }
        keep.insert(entry.to_owned());
    }

    Ok((helper_modules, keep))
}

/// Hook namespaces a package's hooks crate may not take, sorted.
///
/// A project hook `NS.f` is evaluated by the package's hook module, so `NS` must not already
/// name hooks that something else gives a meaning to:
/// - the namespaces k-rust's backend evaluates itself
///   (`k_rust_backend::hook_table::HOST_NAMESPACES`, which a hook table refuses a provider for);
/// - the namespaces its default hook table serves
///   (`k_rust_backend::hook_table::default_table_namespaces`: `KRYPTO`, `HASH`, `SECP256K1`);
/// - the namespaces a hook loader refuses a module for (`k_rust_hook_validate::RESERVED_NAMESPACES`:
///   the backend's, `KCore`'s registry, which adds `RANGEMAP`, and those of the K library k-rust
///   ships, which the last source below also gives), so that a namespace the loader would refuse
///   is refused here first, at planning;
/// - every namespace of a `hook(..)` attribute in the K sources k-rust ships
///   (`crates/k-rust/builtin`, `k_rust::builtin::embedded`), such as `JSON`, `KREFLECTION` and
///   `TIMER`: a definition that requires one of those files declares hooked symbols in that
///   namespace for the operations the file documents, and a module serving the namespace would
///   answer for those symbols too.
///
/// krs-cli reaches k-rust only under its optional `kink` feature, so the list is copied; the
/// `reserved_hook_namespaces_are_derived_from_their_sources` test derives it again from the four
/// sources (scanning the builtin files) and requires the two to be equal.
const RESERVED_HOOK_NAMESPACES: [&str; 25] = [
    "BOOL",
    "BUFFER",
    "BYTES",
    "FFI",
    "FLOAT",
    "HASH",
    "INT",
    "IO",
    "JSON",
    "K",
    "KEQUAL",
    "KREFLECTION",
    "KRYPTO",
    "KVAR",
    "LIST",
    "MAP",
    "MINT",
    "RANGEMAP",
    "RAT",
    "SECP256K1",
    "SET",
    "STRING",
    "SUBSTITUTION",
    "TIMER",
    "UNIFICATION",
];

/// Reads the package's `hooks` metadata, `hooks = { crate = "my_hooks", namespace = "MYHOOKS" }`,
/// absent for a package without a hooks crate. One hooks crate serves the package; its entries
/// are `#[k::hook_fn]` functions, which the package's productions name by path
/// (`hook = my_hooks::f`) and which are built into a module of their own.
///
/// - `crate` is the crate name by which the package's library depends on the hooks crate, a Rust
///   identifier (Cargo's `-` written `_`), resolved among the library's normal dependencies.
///   `krypto` is refused: a two-segment `krypto::` path names the hook catalog, so a crate of
///   that name could not be reached by a path.
/// - `namespace` is the hook namespace of the crate's entries, which a production's hook is
///   written in (`MYHOOKS.f`). It is required, not derived from the crate name: it is part of
///   the definition's hook names, which a crate rename must not move. It is
///   `[A-Z][A-Z0-9_]*`, and none of [`RESERVED_HOOK_NAMESPACES`], whose hooks k-rust gives a
///   meaning to.
/// - No other key is accepted.
fn hooks_metadata(
    krs: &serde_json::Map<String, serde_json::Value>,
    package: &MetadataPackage,
) -> Result<Option<HooksSettings>, PlanningError> {
    const EXPECTED: &str = "expected `hooks = { crate = \"my_hooks\", namespace = \"MYHOOKS\" }`";
    let invalid =
        |message: String| PlanningError::new(PlanningErrorKind::InvalidHooksMetadata, message);
    let Some(value) = krs.get("hooks") else {
        return Ok(None);
    };
    let table = value.as_object().ok_or_else(|| {
        invalid(format!(
            "package `{}` sets `hooks = {value}`; {EXPECTED}",
            package.name
        ))
    })?;
    if let Some(key) = table
        .keys()
        .find(|key| !matches!(key.as_str(), "crate" | "namespace"))
    {
        return Err(invalid(format!(
            "package `{}` sets the unknown `hooks` key `{key}`; {EXPECTED}",
            package.name
        )));
    }
    let string = |key: &str| match table.get(key) {
        None => Err(invalid(format!(
            "package `{}` sets `hooks` without `{key}`; {EXPECTED}",
            package.name
        ))),
        Some(value) => value.as_str().map(str::to_owned).ok_or_else(|| {
            invalid(format!(
                "package `{}` sets `hooks.{key} = {value}`, which is not a string; {EXPECTED}",
                package.name
            ))
        }),
    };
    let crate_name = string("crate")?;
    let namespace = string("namespace")?;
    if !valid_identifier_segment(&crate_name) {
        return Err(invalid(format!(
            "package `{}` sets `hooks.crate = \"{crate_name}\"`, which is not a Rust crate name: name the hooks crate as the library's sources do, with `_` for Cargo's `-`",
            package.name
        )));
    }
    if crate_name == "krypto" {
        return Err(invalid(format!(
            "package `{}` names its hooks crate `krypto`: a two-segment `krypto::` path names KRS's hook catalog, so no function of that crate could be named; rename the dependency (`my_hooks = {{ package = \"..\" }}`)",
            package.name
        )));
    }
    if !is_hook_namespace(&namespace) {
        return Err(invalid(format!(
            "package `{}` sets `hooks.namespace = \"{namespace}\"`; a hook namespace is an uppercase ASCII letter followed by uppercase ASCII letters, digits and `_`",
            package.name
        )));
    }
    if RESERVED_HOOK_NAMESPACES.contains(&namespace.as_str()) {
        return Err(invalid(format!(
            "package `{}` sets `hooks.namespace = \"{namespace}\"`, a namespace k-rust reserves (its backend or its default hook table serves it, a hook loader refuses it, or a K file k-rust ships declares hooks in it); choose another",
            package.name
        )));
    }
    Ok(Some(HooksSettings {
        crate_name,
        namespace,
    }))
}

/// Whether `value` has the form of a hook namespace, `[A-Z][A-Z0-9_]*`.
fn is_hook_namespace(value: &str) -> bool {
    let mut bytes = value.bytes();
    bytes.next().is_some_and(|first| first.is_ascii_uppercase())
        && bytes.all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b'_')
}

/// The package the semantics package `package`'s `hooks.crate` names: its library's normal
/// dependency of that crate name, which is not a selected semantics package (a hooks crate is
/// built on its own into a module, and a semantics library depends on `krs`).
fn resolve_hooks_crate(
    hooks: &HooksSettings,
    package: &MetadataPackage,
    nodes: &BTreeMap<&str, &MetadataNode>,
    packages: &BTreeMap<&str, &MetadataPackage>,
    semantic_ids: &BTreeSet<&str>,
) -> Result<ResolvedHooks, PlanningError> {
    let dependency = nodes[package.id.as_str()]
        .deps
        .iter()
        .find(|dependency| dependency.name == hooks.crate_name && dependency.is_normal())
        .ok_or_else(|| {
            PlanningError::new(
                PlanningErrorKind::InvalidHooksMetadata,
                format!(
                    "package `{}` names its hooks crate `{}`, but its library has no normal dependency of that crate name",
                    package.name, hooks.crate_name
                ),
            )
        })?;
    let hooks_package = packages.get(dependency.pkg.as_str()).ok_or_else(|| {
        PlanningError::new(
            PlanningErrorKind::InvalidMetadata,
            format!(
                "dependency `{}` of package `{}` has no corresponding package",
                dependency.pkg, package.name
            ),
        )
    })?;
    if semantic_ids.contains(hooks_package.id.as_str()) {
        return Err(PlanningError::new(
            PlanningErrorKind::InvalidHooksMetadata,
            format!(
                "package `{}` names the selected semantics package `{}` as its hooks crate `{}`; a hooks crate is a package of its own, built apart from the semantics",
                package.name, hooks_package.name, hooks.crate_name
            ),
        ));
    }
    let library = hooks_package
        .targets
        .iter()
        .find(|target| is_linkable_library_target(target))
        .ok_or_else(|| {
            PlanningError::new(
                PlanningErrorKind::InvalidHooksMetadata,
                format!(
                    "package `{}` names `{}` as its hooks crate, which has no linkable Rust library target",
                    package.name, hooks_package.name
                ),
            )
        })?;
    let krs_hooks_manifest = nodes
        .get(hooks_package.id.as_str())
        .into_iter()
        .flat_map(|node| &node.deps)
        .filter(|dependency| dependency.is_normal())
        .filter_map(|dependency| packages.get(dependency.pkg.as_str()).copied())
        .find(|dependency| dependency.name == "krs-hooks")
        .map(|krs_hooks| PathBuf::from(&krs_hooks.manifest_path));
    Ok(ResolvedHooks {
        crate_name: hooks.crate_name.clone(),
        namespace: hooks.namespace.clone(),
        package_name: hooks_package.name.clone(),
        package_version: hooks_package.version.clone(),
        cargo_package_id: hooks_package.id.clone(),
        manifest_path: PathBuf::from(&hooks_package.manifest_path),
        library_name: library.name.replace('-', "_"),
        krs_hooks_manifest,
    })
}

/// Refuses one hook namespace given by two selected packages: a hook name `NS.f` names one
/// package's entry. Two facets of one package share its `hooks` metadata.
fn ensure_unique_hook_namespaces(facets: &[FacetRecord<'_>]) -> Result<(), PlanningError> {
    let mut owners = BTreeMap::<&str, &MetadataPackage>::new();
    for facet in facets {
        let Some(hooks) = &facet.hooks else {
            continue;
        };
        if let Some(owner) = owners.insert(&hooks.namespace, facet.package)
            && owner.id != facet.package.id
        {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidHooksMetadata,
                format!(
                    "hook namespace `{}` is given by the hooks crates of both `{}` and `{}`",
                    hooks.namespace, owner.name, facet.package.name
                ),
            ));
        }
    }
    Ok(())
}

/// Reads the package's `allow-raw-k` (a boolean, default `false`) and
/// `profile` (`"standard"`, the default, or `"strict"`) metadata.
fn raw_k_metadata(
    krs: &serde_json::Map<String, serde_json::Value>,
    package: &MetadataPackage,
) -> Result<(bool, RawKProfile), PlanningError> {
    let allow_raw_k = match krs.get("allow-raw-k") {
        None => false,
        Some(value) => value.as_bool().ok_or_else(|| {
            PlanningError::new(
                PlanningErrorKind::InvalidRawKMetadata,
                format!(
                    "package `{}` sets `allow-raw-k = {value}`; expected true or false (the default)",
                    package.name
                ),
            )
        })?,
    };
    let profile = match krs.get("profile") {
        None => RawKProfile::default(),
        Some(value) => value
            .as_str()
            .and_then(RawKProfile::from_metadata)
            .ok_or_else(|| {
                PlanningError::new(
                    PlanningErrorKind::InvalidRawKMetadata,
                    format!(
                        "package `{}` sets `profile = {value}`; expected \"standard\" (the default) or \"strict\"",
                        package.name
                    ),
                )
            })?,
    };
    Ok((allow_raw_k, profile))
}

fn selected_library_target(package: &MetadataPackage) -> Result<&MetadataTarget, PlanningError> {
    let eligible = package
        .targets
        .iter()
        .filter(|target| is_linkable_library_target(target))
        .collect::<Vec<_>>();
    match eligible.as_slice() {
        [] => Err(PlanningError::new(
            PlanningErrorKind::MissingLibraryTarget,
            format!(
                "selected semantics package `{}` has no linkable Rust library target",
                package.name
            ),
        )),
        [target] => Ok(*target),
        targets => Err(PlanningError::new(
            PlanningErrorKind::AmbiguousLibraryTarget,
            format!(
                "selected semantics package `{}` has {} linkable Rust library targets: {}",
                package.name,
                targets.len(),
                targets
                    .iter()
                    .map(|target| target.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )),
    }
}

fn is_linkable_library_target(target: &MetadataTarget) -> bool {
    let library_kind = target
        .kind
        .iter()
        .any(|kind| matches!(kind.as_str(), "lib" | "rlib" | "dylib"));
    let rust_linkable_crate_type = target
        .crate_types
        .iter()
        .any(|crate_type| matches!(crate_type.as_str(), "lib" | "rlib" | "dylib"));
    library_kind && rust_linkable_crate_type
}

fn reachable_packages(
    root: &str,
    nodes: &BTreeMap<&str, &MetadataNode>,
) -> Result<BTreeSet<String>, PlanningError> {
    let mut reachable = BTreeSet::new();
    let mut pending = vec![root.to_owned()];
    while let Some(id) = pending.pop() {
        if !reachable.insert(id.clone()) {
            continue;
        }
        let node = nodes.get(id.as_str()).ok_or_else(|| {
            PlanningError::new(
                PlanningErrorKind::InvalidMetadata,
                format!("selected package `{id}` has no resolve node"),
            )
        })?;
        for dependency in &node.dependencies {
            if !nodes.contains_key(dependency.as_str()) {
                return Err(PlanningError::new(
                    PlanningErrorKind::InvalidMetadata,
                    format!("resolve node `{id}` references missing dependency `{dependency}`"),
                ));
            }
            pending.push(dependency.clone());
        }
    }
    Ok(reachable)
}

/// Computes the features activated solely by `root_id`'s (and optional `extra_id`'s) normal
/// dependency closure, avoiding feature unification leakage from unrelated Cargo workspace
/// members.
///
/// Packages reached only via build/dev dependencies are omitted from the returned map so callers
/// fall back to Cargo's resolved `node.features` instead of dropping their features. Also returns
/// an empty map when synthetic test metadata lacks declared `features`/`dependencies` tables.
fn closure_features<'a>(
    root_id: &'a str,
    extra_id: Option<&'a str>,
    closure_ids: &'a [String],
    packages: &BTreeMap<&'a str, &'a MetadataPackage>,
    nodes: &BTreeMap<&'a str, &'a MetadataNode>,
) -> BTreeMap<&'a str, BTreeSet<String>> {
    if closure_ids.iter().any(|id| {
        let pkg = packages[id.as_str()];
        pkg.features.is_none() || pkg.dependencies.is_none()
    }) {
        return BTreeMap::new();
    }

    let closure_set: BTreeSet<&str> = closure_ids.iter().map(String::as_str).collect();
    let mut normal_reached: BTreeSet<&str> = BTreeSet::new();
    let mut activated: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut enabled_opt_deps: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut dep_features: BTreeMap<(&str, String), BTreeSet<String>> = BTreeMap::new();
    let mut weak_dep_features: BTreeMap<(&str, String), BTreeSet<String>> = BTreeMap::new();

    for seed_id in std::iter::once(root_id).chain(extra_id) {
        normal_reached.insert(seed_id);
        if packages[seed_id]
            .features
            .as_ref()
            .is_some_and(|feats| feats.contains_key("default"))
        {
            activated
                .entry(seed_id)
                .or_default()
                .insert("default".to_owned());
        }
    }

    loop {
        let mut changed = false;

        for id in closure_ids {
            let id = id.as_str();
            if !normal_reached.contains(id) {
                continue;
            }
            let pkg = packages[id];
            let declared_features = pkg.features.as_ref().expect("checked above");
            let declared_deps = pkg.dependencies.as_ref().expect("checked above");
            let current_features: Vec<String> = activated
                .get(id)
                .map(|set| set.iter().cloned().collect())
                .unwrap_or_default();

            for feat in current_features {
                let Some(rhs) = declared_features.get(&feat) else {
                    continue;
                };
                for item in rhs {
                    if let Some(dep_key) = item.strip_prefix("dep:") {
                        if enabled_opt_deps
                            .entry(id)
                            .or_default()
                            .insert(dep_key.to_owned())
                        {
                            changed = true;
                        }
                    } else if let Some((dep_key, dep_feat)) = item.split_once("?/") {
                        if weak_dep_features
                            .entry((id, dep_key.to_owned()))
                            .or_default()
                            .insert(dep_feat.to_owned())
                        {
                            changed = true;
                        }
                    } else if let Some((dep_key, dep_feat)) = item.split_once('/') {
                        // In Cargo, `dep/feat` enables the optional dep AND activates any local
                        // feature named `dep` (implicit or explicit) on the current package.
                        if declared_features.contains_key(dep_key)
                            && activated
                                .entry(id)
                                .or_default()
                                .insert(dep_key.to_owned())
                        {
                            changed = true;
                        }
                        if enabled_opt_deps
                            .entry(id)
                            .or_default()
                            .insert(dep_key.to_owned())
                        {
                            changed = true;
                        }
                        if dep_features
                            .entry((id, dep_key.to_owned()))
                            .or_default()
                            .insert(dep_feat.to_owned())
                        {
                            changed = true;
                        }
                    } else {
                        if declared_features.contains_key(item)
                            && activated.entry(id).or_default().insert(item.clone())
                        {
                            changed = true;
                        }
                        let is_opt_dep = declared_deps.iter().any(|dep| {
                            dep.kind.is_none()
                                && dep.optional
                                && dep.rename.as_deref().unwrap_or(&dep.name) == item
                        });
                        if is_opt_dep
                            && enabled_opt_deps.entry(id).or_default().insert(item.clone())
                        {
                            changed = true;
                        }
                    }
                }
            }

            let active_renamed_siblings: BTreeSet<(&str, String)> = declared_deps
                .iter()
                .filter(|dep| dep.kind.is_none())
                .filter(|dep| {
                    let dep_key = dep.rename.as_deref().unwrap_or(&dep.name);
                    !dep.optional
                        || enabled_opt_deps
                            .get(id)
                            .is_some_and(|set| set.contains(dep_key))
                })
                .filter_map(|dep| {
                    dep.rename
                        .as_deref()
                        .map(|rename| (dep.name.as_str(), rename.replace('-', "_")))
                })
                .collect();

            let node = nodes[id];
            for dep in declared_deps.iter().filter(|dep| dep.kind.is_none()) {
                let dep_key = dep.rename.as_deref().unwrap_or(&dep.name);
                let active = !dep.optional
                    || enabled_opt_deps
                        .get(id)
                        .is_some_and(|set| set.contains(dep_key));
                if !active {
                    continue;
                }
                let expected_crate = dep_key.replace('-', "_");
                let target_ids: Vec<&str> = node
                    .deps
                    .iter()
                    .filter(|edge| {
                        if !edge.is_normal() || !closure_set.contains(edge.pkg.as_str()) {
                            return false;
                        }
                        let Some(child) = packages.get(edge.pkg.as_str()) else {
                            return false;
                        };
                        if child.name != dep.name {
                            return false;
                        }
                        if dep.rename.is_some() {
                            edge.name == expected_crate
                        } else {
                            if active_renamed_siblings
                                .contains(&(dep.name.as_str(), edge.name.clone()))
                                && edge.name != expected_crate
                            {
                                return false;
                            }
                            let child_lib_crate = child
                                .targets
                                .iter()
                                .find(|target| {
                                    target.kind.iter().any(|kind| {
                                        matches!(
                                            kind.as_str(),
                                            "lib" | "rlib" | "dylib" | "proc-macro"
                                        )
                                    })
                                })
                                .map(|target| target.name.replace('-', "_"))
                                .unwrap_or_else(|| child.name.replace('-', "_"));
                            edge.name == child_lib_crate || edge.name == expected_crate
                        }
                    })
                    .map(|edge| edge.pkg.as_str())
                    .collect();

                for child_id in target_ids {
                    if normal_reached.insert(child_id) {
                        changed = true;
                    }
                    let child_pkg = packages[child_id];
                    let child_declared = child_pkg.features.as_ref().expect("checked above");
                    if dep.uses_default_features
                        && child_declared.contains_key("default")
                        && activated
                            .entry(child_id)
                            .or_default()
                            .insert("default".to_owned())
                    {
                        changed = true;
                    }
                    for feat in &dep.features {
                        if activated.entry(child_id).or_default().insert(feat.clone()) {
                            changed = true;
                        }
                    }
                    for table in [&dep_features, &weak_dep_features] {
                        if let Some(extra) = table.get(&(id, dep_key.to_owned())) {
                            for feat in extra {
                                if activated.entry(child_id).or_default().insert(feat.clone()) {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }

        if !changed {
            break;
        }
    }

    let mut result = BTreeMap::new();
    for id in normal_reached {
        let resolved_set: BTreeSet<&str> = nodes[id].features.iter().map(String::as_str).collect();
        let scoped = activated
            .remove(id)
            .unwrap_or_default()
            .into_iter()
            .filter(|feat| resolved_set.contains(feat.as_str()))
            .collect();
        result.insert(id, scoped);
    }
    result
}

fn dependency_order(
    root: &str,
    nodes: &BTreeMap<&str, &MetadataNode>,
    packages: &BTreeMap<&str, &MetadataPackage>,
) -> Result<Vec<String>, PlanningError> {
    fn visit(
        id: &str,
        nodes: &BTreeMap<&str, &MetadataNode>,
        packages: &BTreeMap<&str, &MetadataPackage>,
        visiting: &mut BTreeSet<String>,
        visited: &mut BTreeSet<String>,
        output: &mut Vec<String>,
    ) -> Result<(), PlanningError> {
        if visited.contains(id) {
            return Ok(());
        }
        if !visiting.insert(id.to_owned()) {
            return Err(PlanningError::new(
                PlanningErrorKind::DependencyCycle,
                format!("Cargo resolve graph contains a cycle at package `{id}`"),
            ));
        }
        let node = nodes[id];
        let dependencies = node
            .dependencies
            .iter()
            .map(|dependency| (package_sort_key(packages[dependency.as_str()]), dependency))
            .collect::<BTreeSet<_>>();
        for (_, dependency) in dependencies {
            visit(dependency, nodes, packages, visiting, visited, output)?;
        }
        visiting.remove(id);
        visited.insert(id.to_owned());
        output.push(id.to_owned());
        Ok(())
    }

    let mut output = Vec::new();
    visit(
        root,
        nodes,
        packages,
        &mut BTreeSet::new(),
        &mut BTreeSet::new(),
        &mut output,
    )?;
    Ok(output)
}

fn package_sort_key(package: &MetadataPackage) -> (&str, &str, Option<&str>, &str) {
    (
        &package.name,
        &package.version,
        package.source.as_deref(),
        &package.id,
    )
}

fn ensure_unique_namespaces(facets: &[FacetRecord<'_>]) -> Result<(), PlanningError> {
    let mut owners = BTreeMap::<&str, &str>::new();
    for facet in facets {
        if let Some(owner) = owners.insert(&facet.k_namespace, &facet.package.id)
            && owner != facet.package.id
        {
            return Err(PlanningError::new(
                PlanningErrorKind::DuplicateNamespace,
                format!(
                    "KRS namespace `{}` is declared by more than one selected package",
                    facet.k_namespace
                ),
            ));
        }
    }
    Ok(())
}

/// Refuses two selected packages of one Cargo name. A native sentence's `Source` names its file
/// by its package's Cargo name and its package-relative path (krs-ir-levels `place::file_name`),
/// which names one file only while no two packages of the composition share the name; Cargo
/// resolves two packages of one name into one graph when their versions or sources differ.
fn ensure_unique_package_names(facets: &[FacetRecord<'_>]) -> Result<(), PlanningError> {
    let describe = |package: &MetadataPackage| {
        format!(
            "`{} {}` ({})",
            package.name,
            package.version,
            package.source.as_deref().unwrap_or(&package.manifest_path)
        )
    };
    let mut owners = BTreeMap::<&str, &MetadataPackage>::new();
    for facet in facets {
        if let Some(owner) = owners.insert(&facet.package.name, facet.package)
            && owner.id != facet.package.id
        {
            return Err(PlanningError::new(
                PlanningErrorKind::DuplicatePackageName,
                format!(
                    "the selected packages {} and {} are both named `{}`, and a sentence's place names its file by its package's name: rename one of them",
                    describe(owner),
                    describe(facet.package),
                    facet.package.name
                ),
            ));
        }
    }
    Ok(())
}

fn allocate_aliases(packages: Vec<&MetadataPackage>) -> BTreeMap<String, String> {
    let mut packages = packages;
    packages.sort_by(|left, right| package_sort_key(left).cmp(&package_sort_key(right)));
    let mut grouped = BTreeMap::<String, Vec<&MetadataPackage>>::new();
    for package in packages {
        grouped
            .entry(rust_identifier(&package.name))
            .or_default()
            .push(package);
    }
    let mut aliases = BTreeMap::new();
    for (base, mut group) in grouped {
        group.sort_by(|left, right| package_sort_key(left).cmp(&package_sort_key(right)));
        if group.len() == 1 {
            aliases.insert(group[0].id.clone(), base);
        } else {
            for (index, package) in group.into_iter().enumerate() {
                aliases.insert(package.id.clone(), format!("{base}__{}", index + 1));
            }
        }
    }
    aliases
}

fn rust_identifier(name: &str) -> String {
    let mut identifier = String::new();
    let mut previous_underscore = false;
    for character in name.chars() {
        let mapped = if character.is_ascii_alphanumeric() || character == '_' {
            character.to_ascii_lowercase()
        } else {
            '_'
        };
        if mapped == '_' && previous_underscore {
            continue;
        }
        previous_underscore = mapped == '_';
        identifier.push(mapped);
    }
    identifier = identifier.trim_matches('_').to_owned();
    if identifier.is_empty()
        || identifier.starts_with(|character: char| character.is_ascii_digit())
        || keyword::is_keyword(&identifier)
    {
        identifier.insert_str(0, "pkg_");
    }
    identifier
}

fn validate_host_target(target: &str) -> Result<(), PlanningError> {
    if target.is_empty()
        || !target
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.'))
    {
        return Err(PlanningError::new(
            PlanningErrorKind::InvalidHostTarget,
            format!("invalid host target triple `{target}`"),
        ));
    }
    Ok(())
}

fn validate_cfg(cfg: &[KrsCfg]) -> Result<(), PlanningError> {
    for predicate in cfg {
        if !valid_identifier_segment(&predicate.key) {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidCfg,
                format!("invalid cfg predicate name `{}`", predicate.key),
            ));
        }
        if predicate
            .value
            .as_ref()
            .is_some_and(|value| value.contains(['\n', '\r', '\0']))
        {
            return Err(PlanningError::new(
                PlanningErrorKind::InvalidCfg,
                format!("cfg predicate `{}` has an invalid value", predicate.key),
            ));
        }
    }
    Ok(())
}

fn validate_rust_path(path: &[String]) -> Result<(), PlanningError> {
    if path.is_empty()
        || path
            .iter()
            .any(|segment| !valid_identifier_segment(segment))
    {
        return Err(PlanningError::new(
            PlanningErrorKind::InvalidEntrypoint,
            "collector entrypoint must contain only non-empty Rust identifier segments",
        ));
    }
    Ok(())
}

fn validate_runtime_manifest(path: &Path, package: &str) -> Result<(), PlanningError> {
    if path.file_name().and_then(|name| name.to_str()) != Some("Cargo.toml")
        || path.parent().is_none()
    {
        return Err(PlanningError::new(
            PlanningErrorKind::InvalidCollectorRuntime,
            format!(
                "collector runtime package `{package}` has invalid manifest path `{}`",
                path.display()
            ),
        ));
    }
    Ok(())
}

/// Splits `dependencies` into the facets whose package is in `root`'s resolved Cargo dependency
/// closure and the others, each in the order given: a composition rooted at `root` can hold
/// only the first ([`CollectorPlan::resolve_definition`] refuses the others).
///
/// # Errors
///
/// Returns a [`PlanningError`] for inconsistent Cargo metadata, and for a selector that names no
/// package or several.
pub(crate) fn split_by_closure(
    metadata: &CargoMetadata,
    root: &PackageSelector,
    dependencies: &[FacetSelector],
) -> Result<(Vec<FacetSelector>, Vec<FacetSelector>), PlanningError> {
    let packages = package_map(metadata)?;
    let nodes = node_map(metadata, &packages)?;
    let reachable = reachable_packages(&select_package(metadata, root)?.id, &nodes)?;
    let mut inside = Vec::new();
    let mut outside = Vec::new();
    for dependency in dependencies {
        if reachable.contains(&select_package(metadata, &dependency.package)?.id) {
            inside.push(dependency.clone());
        } else {
            outside.push(dependency.clone());
        }
    }
    Ok((inside, outside))
}

/// Return whether a segment is a Rust identifier accepted by KRS planning.
#[must_use]
pub fn valid_identifier_segment(segment: &str) -> bool {
    let mut bytes = segment.bytes();
    matches!(bytes.next(), Some(first) if first.is_ascii_alphabetic() || first == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        && !keyword::is_keyword(segment)
}

fn logical_cargo_source(package: &MetadataPackage, workspace_members: &BTreeSet<&str>) -> String {
    if let Some(source) = &package.source {
        source.clone()
    } else if workspace_members.contains(package.id.as_str()) {
        "workspace".to_owned()
    } else {
        "path".to_owned()
    }
}

/// Stable category for a planning failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum PlanningErrorKind {
    /// Metadata has inconsistent package or resolve records.
    InvalidMetadata,
    /// Full dependency metadata was not supplied.
    MissingResolveGraph,
    /// A package selector matched nothing.
    MissingPackage,
    /// A name selector matched multiple package IDs.
    AmbiguousPackage,
    /// A selected package has no KRS metadata table.
    MissingKrsMetadata,
    /// A selected package has no immutable semantic namespace.
    MissingNamespace,
    /// A selected facet does not exist.
    MissingDefinition,
    /// A selected facet has an invalid metadata shape.
    InvalidDefinition,
    /// A selected semantics package has no linkable Rust library target.
    MissingLibraryTarget,
    /// A selected semantics package has multiple linkable Rust library targets.
    AmbiguousLibraryTarget,
    /// Selected package identity, target, or manifest data is compiler-invalid.
    InvalidPackageContext,
    /// Two selected packages declare the same semantic namespace.
    DuplicateNamespace,
    /// Two selected packages have one Cargo package name.
    DuplicatePackageName,
    /// A dependency facet is not in the root Cargo package closure.
    UnreachableSelection,
    /// The configured collector package is not in the root Cargo package closure.
    UnreachableEntrypoint,
    /// Cargo metadata unexpectedly contains a dependency cycle.
    DependencyCycle,
    /// The requested host target is not a target-triple-shaped value.
    InvalidHostTarget,
    /// A KRS cfg input is not safe Rust cfg syntax.
    InvalidCfg,
    /// The collector function path is invalid.
    InvalidEntrypoint,
    /// A KRS-owned collector runtime manifest path is malformed.
    InvalidCollectorRuntime,
    /// The requested registration mode does not apply to this plan.
    InvalidRegistrationMode,
    /// Explicit registration was requested while `krs` enables `inventory`.
    InventoryFeatureActive,
    /// Explicit registration would omit a non-semantics `krs` dependent.
    UnregisteredKrsDependent,
    /// A definition facet sets the removed `root` or `syntax-root` key.
    RemovedFacetKey,
    /// The package's `int-literals` metadata is not `"signed"` or `"unsigned"`.
    InvalidIntLiterals,
    /// `allow-raw-k` is not a boolean, or `profile` is not "standard" or "strict".
    InvalidRawKMetadata,
    /// The package's `hooks` metadata is malformed, names the `krypto` crate or a reserved or
    /// shared namespace, or names no normal dependency of the package's library.
    InvalidHooksMetadata,
    /// The collector or hook build resolved a different or duplicate `krs` or `krs-hooks`
    /// package than the installed KRS tool.
    FacadeMismatch,
}

/// A typed collector planning failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlanningError {
    kind: PlanningErrorKind,
    message: String,
}

impl PlanningError {
    pub(crate) fn new(kind: PlanningErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }

    /// Machine-readable failure category.
    #[must_use]
    pub const fn kind(&self) -> PlanningErrorKind {
        self.kind
    }
}

impl ToDiagnostic for PlanningError {
    fn to_diagnostic(&self) -> Diagnostic {
        let code = match self.kind {
            PlanningErrorKind::InvalidMetadata => codes::plan::INVALID_METADATA,
            PlanningErrorKind::MissingResolveGraph => codes::plan::MISSING_RESOLVE_GRAPH,
            PlanningErrorKind::MissingPackage => codes::plan::MISSING_PACKAGE,
            PlanningErrorKind::AmbiguousPackage => codes::plan::AMBIGUOUS_PACKAGE,
            PlanningErrorKind::MissingKrsMetadata => codes::plan::MISSING_KRS_METADATA,
            PlanningErrorKind::MissingNamespace => codes::plan::MISSING_NAMESPACE,
            PlanningErrorKind::MissingDefinition => codes::plan::MISSING_DEFINITION,
            // Invalid hooks metadata has no code of its own yet: one is krs-diagnostic's to register.
            PlanningErrorKind::InvalidDefinition | PlanningErrorKind::InvalidHooksMetadata => {
                codes::plan::INVALID_DEFINITION
            }
            PlanningErrorKind::RemovedFacetKey => codes::plan::REMOVED_FACET_KEY,
            PlanningErrorKind::InvalidIntLiterals => codes::plan::INVALID_INT_LITERALS,
            PlanningErrorKind::InvalidRawKMetadata => codes::plan::INVALID_RAW_K_METADATA,
            PlanningErrorKind::MissingLibraryTarget => codes::plan::MISSING_LIBRARY_TARGET,
            PlanningErrorKind::AmbiguousLibraryTarget => codes::plan::AMBIGUOUS_LIBRARY_TARGET,
            PlanningErrorKind::InvalidPackageContext => codes::plan::INVALID_PACKAGE_CONTEXT,
            PlanningErrorKind::DuplicateNamespace => codes::plan::DUPLICATE_NAMESPACE,
            PlanningErrorKind::DuplicatePackageName => codes::plan::DUPLICATE_PACKAGE_NAME,
            PlanningErrorKind::UnreachableSelection => codes::plan::UNREACHABLE_SELECTION,
            PlanningErrorKind::UnreachableEntrypoint => codes::plan::UNREACHABLE_ENTRYPOINT,
            PlanningErrorKind::DependencyCycle => codes::plan::DEPENDENCY_CYCLE,
            PlanningErrorKind::InvalidHostTarget => codes::plan::INVALID_HOST_TARGET,
            PlanningErrorKind::InvalidCfg => codes::plan::INVALID_CFG,
            PlanningErrorKind::InvalidEntrypoint => codes::plan::INVALID_ENTRYPOINT,
            PlanningErrorKind::InvalidCollectorRuntime => codes::plan::INVALID_COLLECTOR_RUNTIME,
            PlanningErrorKind::InvalidRegistrationMode => codes::plan::INVALID_REGISTRATION_MODE,
            PlanningErrorKind::InventoryFeatureActive => codes::plan::INVENTORY_FEATURE_ACTIVE,
            PlanningErrorKind::UnregisteredKrsDependent => codes::plan::UNREGISTERED_KRS_DEPENDENT,
            PlanningErrorKind::FacadeMismatch => codes::plan::FACADE_MISMATCH,
        };
        Diagnostic::error(code, self.to_string(), Location::None)
    }
}

impl fmt::Display for PlanningError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)
    }
}

impl Error for PlanningError {}

pub(crate) fn manifest_directory(path: &Path) -> Result<&Path, PlanningError> {
    path.parent().ok_or_else(|| {
        PlanningError::new(
            PlanningErrorKind::InvalidMetadata,
            format!("manifest path `{}` has no parent directory", path.display()),
        )
    })
}

/// Canonicalizes `path` when it exists on disk, falling back to `path` as given (for synthetic
/// test paths).
#[must_use]
pub(crate) fn normalize_manifest_path(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// Normalizes a `cargo metadata` dependency `source` string into a Cargo `[patch.<key>]` table
/// header.
#[must_use]
pub(crate) fn normalize_patch_source(raw_source: &str) -> Option<PatchKey> {
    if let Some(rest) = raw_source.strip_prefix("git+") {
        let without_frag = rest.split_once('#').map_or(rest, |(head, _)| head);
        let without_query = without_frag
            .split_once('?')
            .map_or(without_frag, |(head, _)| head);
        let mut url = without_query;
        loop {
            let next = url.trim_end_matches('/');
            let next = next.strip_suffix(".git").unwrap_or(next);
            if next.len() == url.len() {
                break;
            }
            url = next;
        }
        if url.is_empty() {
            return None;
        }
        return Some(PatchKey::Url(canonicalize_url_host(url)));
    }
    if let Some(url) = raw_source.strip_prefix("registry+") {
        if url.is_empty() {
            return None;
        }
        let canonical = canonicalize_url_host(url);
        if canonical.trim_end_matches('/') == "https://github.com/rust-lang/crates.io-index" {
            return Some(PatchKey::CratesIo);
        }
        return Some(PatchKey::Url(canonical));
    }
    if let Some(url) = raw_source.strip_prefix("sparse+") {
        if url.is_empty() {
            return None;
        }
        let canonical = canonicalize_url_host(url);
        if canonical.trim_end_matches('/') == "https://index.crates.io" {
            return Some(PatchKey::CratesIo);
        }
        return Some(PatchKey::Url(canonical));
    }
    None
}

fn canonicalize_url_host(url: &str) -> String {
    let Some((scheme, rest)) = url.split_once("://") else {
        return url.to_owned();
    };
    let scheme = scheme.to_ascii_lowercase();
    if rest.starts_with('/') {
        return format!("{scheme}://{rest}");
    }
    let (authority, tail) = rest
        .find('/')
        .map_or((rest, ""), |slash| (&rest[..slash], &rest[slash..]));
    let authority = authority.rsplit_once('@').map_or_else(
        || authority.to_ascii_lowercase(),
        |(userinfo, host_port)| format!("{userinfo}@{}", host_port.to_ascii_lowercase()),
    );
    format!("{scheme}://{authority}{tail}")
}

/// Renders `[patch.<key>]` TOML sections for `patches`, or an empty string when `patches` is
/// empty.
#[must_use]
pub(crate) fn render_patch_sections(patches: &RuntimePatches) -> String {
    let mut output = String::new();
    for (key, entries) in &patches.tables {
        if entries.is_empty() {
            continue;
        }
        output.push_str("\n[patch.");
        match key {
            PatchKey::CratesIo => output.push_str("crates-io"),
            PatchKey::Url(url) => {
                output.push_str(&toml_edit::Value::from(url.as_str()).to_string());
            }
        }
        output.push_str("]\n");
        for (package_name, directory) in entries {
            output.push_str(package_name);
            output.push_str(" = { path = ");
            output.push_str(
                &toml_edit::Value::from(directory.to_string_lossy().as_ref()).to_string(),
            );
            output.push_str(" }\n");
        }
    }
    output
}

fn non_dev_dependency_ids(node: &MetadataNode) -> Vec<&str> {
    if node.deps.is_empty() {
        return node.dependencies.iter().map(String::as_str).collect();
    }
    node.deps
        .iter()
        .filter(|dep| {
            dep.dep_kinds.is_empty()
                || dep
                    .dep_kinds
                    .iter()
                    .any(|kind| kind.kind.as_deref() != Some("dev"))
        })
        .map(|dep| dep.pkg.as_str())
        .collect()
}

fn non_dev_closure<'a>(
    roots: &[&str],
    nodes: &BTreeMap<&'a str, &'a MetadataNode>,
) -> BTreeSet<&'a str> {
    let mut closure = BTreeSet::new();
    let mut pending: Vec<&'a str> = roots
        .iter()
        .filter_map(|root| nodes.get_key_value(*root).map(|(key, _)| *key))
        .collect();
    while let Some(id) = pending.pop() {
        if !closure.insert(id) {
            continue;
        }
        if let Some(node) = nodes.get(id) {
            pending.extend(non_dev_dependency_ids(node));
        }
    }
    closure
}

/// Computes `[patch.*]` entries for the non-dev dependency closure rooted at `roots`, scanning
/// only packages outside `runtime.workspace_crates` (boundary-only scan so internal path edges of
/// patched `k-rust` crates never trigger unused-patch warnings).
///
/// Fails fast with [`PlanningErrorKind::FacadeMismatch`] if any non-runtime package depends on
/// `facade_name` (`"krs"` or `"krs-hooks"`) via a local `path` dependency (`dep.source.is_none()`)
/// whose resolved manifest differs from `runtime`'s manifest for `facade_name`.
pub(crate) fn extract_runtime_patches(
    metadata: &CargoMetadata,
    roots: &[&str],
    runtime: &CollectorRuntime,
    facade_name: &str,
) -> Result<RuntimePatches, PlanningError> {
    let packages = package_map(metadata)?;
    let nodes = node_map(metadata, &packages)?;
    let closure = non_dev_closure(roots, &nodes);
    let mut patches = RuntimePatches::default();

    for id in closure {
        let Some(package) = packages.get(id).copied() else {
            continue;
        };
        if runtime.contains_crate(&package.name) {
            continue;
        }
        let resolved_children: Vec<&MetadataPackage> = nodes
            .get(id)
            .map(|node| {
                non_dev_dependency_ids(node)
                    .into_iter()
                    .filter_map(|child_id| packages.get(child_id).copied())
                    .collect()
            })
            .unwrap_or_default();

        for dep in package.dependencies.iter().flatten() {
            if dep.kind.as_deref() == Some("dev") {
                continue;
            }
            let Some(runtime_manifest) = runtime.crate_manifest(&dep.name) else {
                continue;
            };
            if dep.optional
                && !resolved_children
                    .iter()
                    .any(|child| child.name == dep.name)
            {
                continue;
            }
            match &dep.source {
                Some(raw_source) => {
                    if let Some(patch_key) = normalize_patch_source(raw_source) {
                        let directory = manifest_directory(runtime_manifest)?;
                        patches
                            .tables
                            .entry(patch_key)
                            .or_default()
                            .insert(dep.name.clone(), directory.to_path_buf());
                    }
                }
                None if dep.name == facade_name => {
                    let expected = normalize_manifest_path(runtime_manifest);
                    for child in resolved_children
                        .iter()
                        .filter(|child| child.name == facade_name && child.source.is_none())
                    {
                        let actual = normalize_manifest_path(Path::new(&child.manifest_path));
                        if actual != expected {
                            let expected_dir = expected.parent().unwrap_or(expected.as_path());
                            return Err(PlanningError::new(
                                PlanningErrorKind::FacadeMismatch,
                                format!(
                                    "package `{}` depends on `{facade_name}` via a local path (`{}`), which differs from the installed KRS tool's `{facade_name}` (`{}`); Cargo `[patch]` cannot override local path dependencies — point the path dependency to `{}` or depend on `{facade_name}` via git or a registry",
                                    package.name,
                                    actual.display(),
                                    expected.display(),
                                    expected_dir.display(),
                                ),
                            ));
                        }
                    }
                }
                None => {}
            }
        }
    }

    Ok(patches)
}

#[cfg(test)]
mod tests {
    use super::{PlanningErrorKind, RESERVED_HOOK_NAMESPACES, hooks_metadata};
    use crate::metadata::MetadataPackage;
    use krs_ir::HooksSettings;
    use serde_json::{Value, json};

    fn package(hooks: Option<Value>) -> MetadataPackage {
        let mut krs = json!({ "k-namespace": "ORG-EXAMPLE", "definitions": { "main": {} } });
        if let Some(hooks) = hooks {
            krs["hooks"] = hooks;
        }
        serde_json::from_value(json!({
            "id": "semantics 0.1.0 (path+file:///semantics)",
            "name": "semantics",
            "version": "0.1.0",
            "source": null,
            "manifest_path": "/semantics/Cargo.toml",
            "metadata": { "krs": krs },
            "targets": []
        }))
        .unwrap()
    }

    fn read(hooks: Option<Value>) -> Result<Option<HooksSettings>, super::PlanningError> {
        let package = package(hooks);
        let krs = package.metadata["krs"].as_object().unwrap().clone();
        hooks_metadata(&krs, &package)
    }

    #[test]
    fn hooks_metadata_present_and_absent() {
        assert_eq!(read(None).unwrap(), None);
        assert_eq!(
            read(Some(
                json!({ "crate": "my_hooks", "namespace": "MY_HOOKS2" })
            ))
            .unwrap(),
            Some(HooksSettings {
                crate_name: "my_hooks".into(),
                namespace: "MY_HOOKS2".into(),
            })
        );
    }

    #[test]
    fn malformed_hooks_metadata_is_refused() {
        for (hooks, expected) in [
            (json!("my_hooks"), "expected `hooks = {"),
            (json!({ "crate": "my_hooks" }), "without `namespace`"),
            (json!({ "namespace": "MYHOOKS" }), "without `crate`"),
            (
                json!({ "crate": "my_hooks", "namespace": 7 }),
                "`hooks.namespace = 7`, which is not a string",
            ),
            (
                json!({ "crate": "my_hooks", "namespace": "MYHOOKS", "path": "x" }),
                "unknown `hooks` key `path`",
            ),
            (
                json!({ "crate": "my-hooks", "namespace": "MYHOOKS" }),
                "is not a Rust crate name",
            ),
            (
                json!({ "crate": "fn", "namespace": "MYHOOKS" }),
                "is not a Rust crate name",
            ),
            (
                json!({ "crate": "my_hooks", "namespace": "MyHooks" }),
                "a hook namespace is an uppercase ASCII letter",
            ),
            (
                json!({ "crate": "my_hooks", "namespace": "" }),
                "a hook namespace is an uppercase ASCII letter",
            ),
            (
                json!({ "crate": "my_hooks", "namespace": "1HOOKS" }),
                "a hook namespace is an uppercase ASCII letter",
            ),
        ] {
            let error = read(Some(hooks.clone())).unwrap_err();
            assert_eq!(
                error.kind(),
                PlanningErrorKind::InvalidHooksMetadata,
                "{hooks}"
            );
            assert!(error.to_string().contains(expected), "{hooks}: {error}");
        }
    }

    /// A two-segment `krypto::` path names the hook catalog, so a hooks crate of that name could
    /// not be reached by a path.
    #[test]
    fn a_hooks_crate_named_krypto_is_refused() {
        let error = read(Some(json!({ "crate": "krypto", "namespace": "MYHOOKS" }))).unwrap_err();
        assert_eq!(error.kind(), PlanningErrorKind::InvalidHooksMetadata);
        assert!(
            error.to_string().contains("names its hooks crate `krypto`"),
            "{error}"
        );
    }

    #[test]
    fn a_reserved_namespace_is_refused() {
        for namespace in [
            "INT",
            "BYTES",
            "KRYPTO",
            "SECP256K1",
            "RANGEMAP",
            "JSON",
            "KREFLECTION",
        ] {
            let error =
                read(Some(json!({ "crate": "my_hooks", "namespace": namespace }))).unwrap_err();
            assert_eq!(error.kind(), PlanningErrorKind::InvalidHooksMetadata);
            assert!(
                error.to_string().contains("a namespace k-rust reserves"),
                "{namespace}: {error}"
            );
        }
    }

    /// The namespaces of the `hook(..)` attributes of `text`, a K source: each `hook(NS.` whose
    /// `hook` is a whole attribute key (not `smt-hook(` or `hook-..(`), with `NS` of the form
    /// of a hook namespace. A sort hook (`hook(BYTES.Bytes)`) counts, as does a hook in a block
    /// a K file leaves out of its definition: reserving a namespace too many is safe.
    fn hook_attribute_namespaces(text: &str) -> std::collections::BTreeSet<String> {
        let mut namespaces = std::collections::BTreeSet::new();
        for (at, _) in text.match_indices("hook(") {
            let key_starts = text[..at]
                .chars()
                .next_back()
                .is_none_or(|before| !(before.is_ascii_alphanumeric() || "-_.".contains(before)));
            let rest = &text[at + "hook(".len()..];
            let Some((namespace, _)) = rest.split_once('.') else {
                continue;
            };
            if key_starts && super::is_hook_namespace(namespace) {
                namespaces.insert(namespace.to_owned());
            }
        }
        namespaces
    }

    #[test]
    fn the_builtin_scan_reads_attribute_keys_only() {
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

    /// The copied list is the union of its sources: every namespace k-rust's backend evaluates
    /// itself or its default hook table serves, every namespace a hook loader refuses, and every
    /// namespace of a `hook(..)` attribute in the K sources k-rust ships, read from the files, so
    /// a namespace a new or edited builtin file brings fails this test until it is reserved.
    #[test]
    fn reserved_hook_namespaces_are_derived_from_their_sources() {
        use k_rust::k_rust_backend::hook_table::{HOST_NAMESPACES, default_table_namespaces};
        let builtin =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../crates/k-rust/builtin");
        let mut scanned = std::collections::BTreeSet::new();
        let mut files = 0_usize;
        for file in std::fs::read_dir(&builtin).unwrap() {
            let file = file.unwrap();
            let name = file.file_name().into_string().unwrap();
            let text = std::fs::read_to_string(file.path()).unwrap();
            // The directory is what k-rust ships: each file is the embedded source of its name.
            let embedded = k_rust::builtin::embedded(&name)
                .unwrap_or_else(|| panic!("{name} is in {} but not shipped", builtin.display()));
            assert_eq!(embedded.text, text, "{name}");
            scanned.extend(hook_attribute_namespaces(&text));
            files += 1;
        }
        assert!(files >= 9, "{files} builtin files in {}", builtin.display());
        for namespace in ["JSON", "KREFLECTION", "RANGEMAP", "INT"] {
            assert!(scanned.contains(namespace), "{namespace}: {scanned:?}");
        }
        let derived = HOST_NAMESPACES
            .iter()
            .copied()
            .chain(default_table_namespaces())
            .chain(k_rust_hook_validate::RESERVED_NAMESPACES)
            .map(str::to_owned)
            .chain(scanned)
            .collect::<std::collections::BTreeSet<_>>();
        let reserved = RESERVED_HOOK_NAMESPACES
            .iter()
            .copied()
            .map(str::to_owned)
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            reserved.len(),
            RESERVED_HOOK_NAMESPACES.len(),
            "a namespace twice"
        );
        assert!(
            RESERVED_HOOK_NAMESPACES.is_sorted(),
            "RESERVED_HOOK_NAMESPACES is sorted"
        );
        assert_eq!(reserved, derived);
    }

    #[test]
    fn normalize_patch_source_handles_registries_and_deduplicates_git_urls() {
        use super::{PatchKey, normalize_patch_source};

        assert_eq!(
            normalize_patch_source("registry+https://github.com/rust-lang/crates.io-index"),
            Some(PatchKey::CratesIo)
        );
        assert_eq!(
            normalize_patch_source("sparse+https://index.crates.io/"),
            Some(PatchKey::CratesIo)
        );
        assert_eq!(
            normalize_patch_source("git+https://github.com/org/k-rust?rev=deadbeef#deadbeef"),
            Some(PatchKey::Url("https://github.com/org/k-rust".to_owned()))
        );
        assert_eq!(
            normalize_patch_source("git+https://GitHub.COM/org/k-rust.git/?branch=main#012345"),
            Some(PatchKey::Url("https://github.com/org/k-rust".to_owned()))
        );
        assert_eq!(
            normalize_patch_source("git+file:///tmp/k-rust.git?branch=dev"),
            Some(PatchKey::Url("file:///tmp/k-rust".to_owned()))
        );
        assert_eq!(
            normalize_patch_source("registry+https://private.example/index"),
            Some(PatchKey::Url("https://private.example/index".to_owned()))
        );
        assert_eq!(
            normalize_patch_source("sparse+https://private.example/sparse/"),
            Some(PatchKey::Url("https://private.example/sparse/".to_owned()))
        );
        assert_eq!(normalize_patch_source("path+file:///local/crate"), None);
    }

    fn test_runtime() -> super::CollectorRuntime {
        let mut workspace_crates = std::collections::BTreeMap::new();
        for (name, dir) in [
            ("krs", "/tool/krs"),
            ("krs-collector", "/tool/krs-collector"),
            ("krs-macros", "/tool/krs-macros"),
            ("krs-hooks", "/tool/krs-hooks"),
            ("krs-ir", "/tool/krs-ir"),
        ] {
            workspace_crates.insert(
                name.to_owned(),
                super::RuntimeCrate {
                    manifest_path: std::path::PathBuf::from(format!("{dir}/Cargo.toml")),
                    version: "0.1.0".to_owned(),
                },
            );
        }
        super::CollectorRuntime {
            host_manifest: std::path::PathBuf::from("/tool/krs/Cargo.toml"),
            collector_manifest: std::path::PathBuf::from("/tool/krs-collector/Cargo.toml"),
            workspace_crates,
        }
    }

    fn boundary_test_metadata() -> crate::metadata::CargoMetadata {
        let pkg = |id: &str, name: &str, source: Option<&str>, manifest: &str, deps: Value| {
            json!({
                "id": id, "name": name, "version": "0.1.0", "source": source,
                "manifest_path": manifest, "dependencies": deps,
                "targets": [{ "name": name.replace('-', "_"), "kind": ["lib"], "crate_types": ["lib"] }]
            })
        };
        let edge = |name: &str, pkg: &str, kind: Option<&str>| {
            json!({ "name": name, "pkg": pkg, "dep_kinds": [{ "kind": kind }] })
        };
        crate::metadata::CargoMetadata::from_json(
            &serde_json::to_vec(&json!({
                "packages": [
                    pkg("lang", "lang", None, "/user/lang/Cargo.toml", json!([
                        { "name": "krs", "source": "git+https://github.com/org/k-rust?rev=aaa", "kind": null },
                        { "name": "helper", "source": null, "kind": null },
                        { "name": "krs-ir", "source": "git+https://github.com/org/k-rust?rev=aaa", "kind": "dev" },
                        { "name": "dev-only", "source": null, "kind": "dev" }
                    ])),
                    pkg("helper", "helper", None, "/user/helper/Cargo.toml", json!([
                        { "name": "krs", "source": "git+https://GITHUB.COM/org/k-rust.git?branch=main", "kind": null },
                        { "name": "krs-hooks", "source": "sparse+https://index.crates.io/", "kind": null }
                    ])),
                    pkg("dev-only", "dev-only", None, "/user/dev-only/Cargo.toml", json!([
                        { "name": "krs-collector", "source": "git+https://github.com/org/k-rust?rev=aaa", "kind": null }
                    ])),
                    pkg("krs-git", "krs", Some("git+https://github.com/org/k-rust?rev=aaa#aaa"), "/cargo/git/krs/Cargo.toml", json!([
                        { "name": "krs-macros", "source": "git+https://github.com/org/k-rust?rev=aaa", "kind": null }
                    ])),
                    pkg("krs-macros-git", "krs-macros", Some("git+https://github.com/org/k-rust?rev=aaa#aaa"), "/cargo/git/krs-macros/Cargo.toml", json!([])),
                    pkg("krs-hooks-reg", "krs-hooks", Some("sparse+https://index.crates.io/"), "/cargo/reg/krs-hooks/Cargo.toml", json!([])),
                    pkg("krs-collector-git", "krs-collector", Some("git+https://github.com/org/k-rust?rev=aaa#aaa"), "/cargo/git/krs-collector/Cargo.toml", json!([]))
                ],
                "resolve": {
                    "nodes": [
                        { "id": "lang", "features": [], "dependencies": ["krs-git", "helper", "dev-only"],
                          "deps": [edge("krs", "krs-git", None), edge("helper", "helper", None), edge("dev_only", "dev-only", Some("dev"))] },
                        { "id": "helper", "features": [], "dependencies": ["krs-git", "krs-hooks-reg"],
                          "deps": [edge("krs", "krs-git", None), edge("krs_hooks", "krs-hooks-reg", None)] },
                        { "id": "dev-only", "features": [], "dependencies": ["krs-collector-git"],
                          "deps": [edge("krs_collector", "krs-collector-git", None)] },
                        { "id": "krs-git", "features": [], "dependencies": ["krs-macros-git"],
                          "deps": [edge("krs_macros", "krs-macros-git", None)] },
                        { "id": "krs-macros-git", "features": [], "dependencies": [] },
                        { "id": "krs-hooks-reg", "features": [], "dependencies": [] },
                        { "id": "krs-collector-git", "features": [], "dependencies": [] }
                    ]
                },
                "workspace_members": ["lang"]
            }))
            .unwrap(),
        )
        .unwrap()
    }

    #[test]
    fn extract_runtime_patches_scans_boundary_only_and_filters_dev_deps() {
        let metadata = boundary_test_metadata();
        let patches =
            super::extract_runtime_patches(&metadata, &["lang"], &test_runtime(), "krs").unwrap();
        let rendered = super::render_patch_sections(&patches);
        assert_eq!(
            rendered,
            concat!(
                "\n[patch.crates-io]\n",
                "krs-hooks = { path = \"/tool/krs-hooks\" }\n",
                "\n[patch.\"https://github.com/org/k-rust\"]\n",
                "krs = { path = \"/tool/krs\" }\n",
            )
        );
        assert!(
            !rendered.contains("krs-macros"),
            "internal edge of krs must not be patched:\n{rendered}"
        );
        assert!(
            !rendered.contains("krs-ir") && !rendered.contains("krs-collector"),
            "dev dependencies must not be patched:\n{rendered}"
        );
    }

    #[test]
    fn extract_runtime_patches_rejects_conflicting_local_path_facade() {
        let metadata = crate::metadata::CargoMetadata::from_json(
            &serde_json::to_vec(&json!({
                "packages": [
                    {
                        "id": "lang", "name": "lang", "version": "0.1.0", "source": null,
                        "manifest_path": "/user/lang/Cargo.toml",
                        "dependencies": [
                            { "name": "krs", "source": null, "kind": null }
                        ],
                        "targets": [{ "name": "lang", "kind": ["lib"], "crate_types": ["lib"] }]
                    },
                    {
                        "id": "krs-other", "name": "krs", "version": "0.1.0", "source": null,
                        "manifest_path": "/other-checkout/krs/Cargo.toml",
                        "dependencies": [],
                        "targets": [{ "name": "krs", "kind": ["lib"], "crate_types": ["lib"] }]
                    }
                ],
                "resolve": {
                    "nodes": [
                        {
                            "id": "lang", "features": [],
                            "dependencies": ["krs-other"],
                            "deps": [{ "name": "krs", "pkg": "krs-other", "dep_kinds": [{ "kind": null }] }]
                        },
                        { "id": "krs-other", "features": [], "dependencies": [] }
                    ]
                },
                "workspace_members": ["lang"]
            }))
            .unwrap(),
        )
        .unwrap();

        let error =
            super::extract_runtime_patches(&metadata, &["lang"], &test_runtime(), "krs")
                .unwrap_err();
        assert_eq!(error.kind(), PlanningErrorKind::FacadeMismatch);
        assert!(
            error.to_string().contains("/other-checkout/krs/Cargo.toml")
                && error.to_string().contains("/tool/krs/Cargo.toml"),
            "{error}"
        );
    }
}
