//! Building a package's hooks crate into its hook module (`docs/hook-module-abi.md`).
//!
//! A semantics package that names a hooks crate in its metadata
//! (`[package.metadata.krs] hooks = { crate, namespace }`) has its productions' `hook = path`
//! functions computed by a hook module: a wasm32 core module whose one provider serves the
//! package's namespace. A wasm module has no start function, so a `#[k::hook_fn]` cannot register
//! itself; and a proc macro cannot enumerate its siblings. So krs generates a *wrapper*, a
//! `cdylib` over the hooks crate that lists the entries the Definition IR's `ProjectHook`
//! attributes name, and builds it.
//!
//! The module's identity is the SHA-256 of its stripped bytes, and a result that evaluated a hook
//! holds relative to that identity. So the bytes must be a function of what the identity is meant
//! to name (the sources, the lock file, the toolchain, the profile and the flags), not of where
//! anything was built. The build therefore fixes each input that reaches the bytes:
//!
//! - **toolchain**: [`TOOLCHAIN`], selected through rustup for the build and for every `rustc`
//!   query it depends on (`RUSTUP_TOOLCHAIN`, overriding an inherited selection such as
//!   `cargo +stable`'s, and the rustup proxies `cargo` and `rustc` rather than `$CARGO`), and
//!   checked against `rustc -vV`;
//! - **profile**: [`PROFILE_SETTINGS`], every key given on the command line (`--config`), which
//!   outranks a profile the package's or the user's Cargo configuration sets;
//! - **flags**: `CARGO_ENCODED_RUSTFLAGS`, which outranks every other source of rustflags, holds
//!   `--cfg krs_hook_module` (under which `#[k::hook_fn]` emits the module side and krs-hooks
//!   depends on the guest glue) and one `--remap-path-prefix` for each machine-specific path a
//!   panic location can name: every path package of the wrapper's graph (the wrapper, the hooks
//!   crate, krs-hooks and the crates under them, which are outside the wrapper's workspace and so
//!   named by absolute path), `CARGO_HOME` and `RUSTUP_HOME` each as given and with symlinks
//!   resolved (Cargo names registry sources under `CARGO_HOME` as given), the toolchain's sysroot
//!   and the wrapper's target directory;
//! - **no compiler cache**: `RUSTC_WRAPPER` and `RUSTC_WORKSPACE_WRAPPER` emptied, so no object
//!   comes from another build;
//! - **lock file**: the wrapper's `Cargo.lock` is seeded from the package workspace's, so every
//!   package resolves to the version the package itself builds with.
//!
//! The built module is then stripped of its custom sections ([`strip_custom_sections`]): the
//! debug, `name`, `producers` and `target_features` sections carry nothing a host needs, and the
//! ABI refuses a module that has one.
//!
//! The wrapper lives under the package's Cargo target directory,
//! `krs/hook-modules/<NAMESPACE>/`, with a target directory of its own (the cfg and the flags
//! change every crate of the graph, so nothing is shared with the host build).

use super::CommandError;
use crate::metadata::CargoMetadata;
use crate::plan::{
    CollectorPlan, CollectorRuntime, ResolvedHooks, RuntimePatches, extract_runtime_patches,
    render_patch_sections, valid_identifier_segment,
};
use krs_ir::measure::Measurement;
use krs_ir_levels::{DefinitionIr, DefinitionSentence};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The toolchain every hook module is built with: a module's bytes, and so its identity, depend
/// on the compiler. The release KRS's own crates are built with (`krs/Krs.lock` `[cargo] msrv`).
pub(crate) const TOOLCHAIN: &str = "1.99.0";

/// The target of a hook module: a core module with no imports (`docs/hook-module-abi.md`).
pub(crate) const TARGET: &str = "wasm32-unknown-unknown";

/// The Cargo profile of the module build, defined by [`PROFILE_SETTINGS`].
const PROFILE: &str = "hook-module";

/// The module profile: the release profile with `panic = "abort"` (a panic is a trap), fat LTO
/// and one codegen unit (what reaches the module is what a call can reach), no debug
/// information, and no strip by rustc (the build strips a copy itself). Every other key that
/// changes the compiled code is given its release default, so that no Cargo configuration in
/// scope of the build changes it.
const PROFILE_SETTINGS: [(&str, &str); 11] = [
    ("inherits", "\"release\""),
    ("opt-level", "3"),
    ("debug", "false"),
    ("debug-assertions", "false"),
    ("overflow-checks", "false"),
    ("lto", "true"),
    ("panic", "\"abort\""),
    ("codegen-units", "1"),
    ("incremental", "false"),
    ("rpath", "false"),
    ("strip", "\"none\""),
];

/// The name of the generated wrapper package. It is the same for every module, so that the
/// wrapper's crate name, which reaches symbol mangling, names nothing of the package.
const WRAPPER_PACKAGE: &str = "krs-hook-module";

/// The wrapper's file name for the module it builds, before stripping.
const WRAPPER_ARTIFACT: &str = "krs_hook_module.wasm";

/// The dependency key by which the wrapper names krs-hooks, chosen so that it cannot be a hooks
/// crate's own crate name, which a [`valid_identifier_segment`] beginning with `__krs` is not
/// expected to be.
const KRS_HOOKS_ALIAS: &str = "__krs_hooks";

const MARKER: &str = "KRS generated hook-module wrapper; safe to replace.\n";

/// A package's hook module: the stripped bytes of its hooks crate built for [`TARGET`], which
/// serve the hooks of `namespace`, and their identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct HookModule {
    /// The namespace the module's one provider serves (the package's `hooks.namespace`).
    pub(crate) namespace: String,
    /// The module, stripped: the bytes a host loads.
    pub(crate) bytes: Vec<u8>,
    /// The module's identity: the SHA-256 of `bytes`, 64 lowercase hexadecimal digits.
    pub(crate) sha256: String,
    /// The file the build wrote `bytes` to, under the target directory
    /// (`krs/hook-modules/<NAMESPACE>/module.wasm`): where a tool that reads the module from a
    /// file (`krs kink`'s engine, kink-flow) reads these bytes.
    #[cfg(feature = "kink")]
    pub(crate) path: PathBuf,
}

/// The entries one namespace's module serves: each local name with the function's path from its
/// crate root, in name order (the module's manifest order).
#[derive(Debug, Default)]
struct NamespaceEntries {
    /// The Cargo name and version of the hooks package that defines them.
    package: Option<(String, String)>,
    entries: BTreeMap<String, String>,
}

/// The hook modules of the facets of `plan` that name a hooks crate, built from the entries
/// `definition`'s `ProjectHook` attributes name: one module per namespace whose entries the
/// definition uses, in namespace order. A plan without a hooks crate builds nothing; a hooks
/// crate none of whose functions a production names gets no module, since it serves nothing.
///
/// # Errors
///
/// - an entry whose namespace no facet's hooks crate has, or whose package is not that crate;
/// - two functions of one namespace with one local name (the module could serve only one);
/// - a malformed entry path, a hooks crate without krs-hooks, or a wrapper directory that is not
///   KRS's;
/// - a toolchain other than [`TOOLCHAIN`], a failed build, or a built module that is not a wasm
///   module.
pub(super) fn build_hook_modules(
    plan: &CollectorPlan,
    definition: &DefinitionIr,
    metadata: &CargoMetadata,
    measurement: &mut Measurement,
) -> Result<Vec<HookModule>, CommandError> {
    let crates = plan
        .facets()
        .iter()
        .filter_map(|facet| facet.hooks.as_ref())
        .map(|hooks| (hooks.namespace.as_str(), hooks))
        .collect::<BTreeMap<_, _>>();
    if crates.is_empty() {
        return Ok(Vec::new());
    }
    let namespaces = project_hook_entries(definition)?;
    if namespaces.is_empty() {
        return Ok(Vec::new());
    }
    let target = metadata.target_directory.as_deref().map(Path::new);
    let Some(target) = target.filter(|target| target.is_absolute()) else {
        return Err(CommandError::InvalidMetadata(
            "Cargo metadata did not provide an absolute target_directory".to_owned(),
        ));
    };
    let seed_lock = metadata
        .workspace_root
        .as_deref()
        .map(|root| Path::new(root).join("Cargo.lock"))
        .filter(|lock| lock.is_file());
    measurement.timings.try_span("hooks.build", |_| {
        namespaces
            .iter()
            .map(|(namespace, served)| {
                let hooks = crates.get(namespace.as_str()).ok_or_else(|| {
                    CommandError::InvalidRequest(format!(
                        "the definition names hooks of the namespace `{namespace}`, which no selected package's hooks crate serves"
                    ))
                })?;
                let source = ModuleSource::of(
                    hooks,
                    served,
                    seed_lock.as_deref(),
                    metadata,
                    plan.runtime(),
                )?;
                let directory = target.join("krs").join("hook-modules").join(namespace);
                source.build(&directory)
            })
            .collect()
    })
}

/// The entries of `definition`'s `ProjectHook` attributes, by namespace.
fn project_hook_entries(
    definition: &DefinitionIr,
) -> Result<BTreeMap<String, NamespaceEntries>, CommandError> {
    let mut namespaces = BTreeMap::<String, NamespaceEntries>::new();
    let attributes = definition
        .modules()
        .iter()
        .flat_map(krs_ir_levels::DefinitionModule::sentences)
        .filter_map(|sentence| match sentence {
            DefinitionSentence::Production(production) => Some(production.attributes()),
            _ => None,
        })
        .flatten();
    for attribute in attributes {
        let krs_ir::ProductionAttribute::ProjectHook {
            package,
            rust_path,
            namespace,
            name,
            ..
        } = attribute
        else {
            continue;
        };
        let served = namespaces.entry(namespace.clone()).or_default();
        let defining = (package.cargo_name.clone(), package.cargo_version.clone());
        match &served.package {
            None => served.package = Some(defining),
            Some(first) if *first == defining => {}
            Some((first, version)) => {
                return Err(CommandError::InvalidRequest(format!(
                    "the hooks of the namespace `{namespace}` come from two packages, `{first}` {version} and `{}` {}",
                    package.cargo_name, package.cargo_version
                )));
            }
        }
        match served.entries.get(name) {
            None => {
                served.entries.insert(name.clone(), rust_path.clone());
            }
            Some(path) if path == rust_path => {}
            Some(path) => {
                return Err(CommandError::InvalidRequest(format!(
                    "the hook `{namespace}.{name}` names two functions, `{path}` and `{rust_path}`; a hook module serves one entry of each name"
                )));
            }
        }
    }
    Ok(namespaces)
}

/// What one hook module is built from.
#[derive(Debug)]
struct ModuleSource<'a> {
    /// The namespace the module serves.
    namespace: &'a str,
    /// The hooks crate's Cargo package name, also the module provider's name.
    package: &'a str,
    /// The hooks crate's package directory.
    directory: &'a Path,
    /// The hooks crate's library crate name, each entry path's first segment.
    library: &'a str,
    /// The directory of the krs-hooks package the hooks crate depends on.
    krs_hooks: &'a Path,
    /// Each entry's local name and path from the crate root, in manifest order.
    entries: &'a BTreeMap<String, String>,
    /// The lock file the wrapper's is seeded from, when the package's workspace has one.
    seed_lock: Option<&'a Path>,
    /// `[patch.*]` tables redirecting external `k-rust` workspace crate edges onto the installed
    /// KRS checkout.
    patches: RuntimePatches,
    /// Crate names that may resolve to local path (`source = None`) in `wrapper/Cargo.lock` while
    /// having a non-path source in the workspace seed `Cargo.lock`.
    patched_to_path: BTreeSet<String>,
}

impl<'a> ModuleSource<'a> {
    /// The module of `hooks`'s crate serving `served`, checked against the crate.
    fn of(
        hooks: &'a ResolvedHooks,
        served: &'a NamespaceEntries,
        seed_lock: Option<&'a Path>,
        metadata: &CargoMetadata,
        runtime: Option<&'a CollectorRuntime>,
    ) -> Result<Self, CommandError> {
        let namespace = hooks.namespace.as_str();
        if let Some((name, version)) = &served.package
            && (*name != hooks.package_name || *version != hooks.package_version)
        {
            return Err(CommandError::InvalidRequest(format!(
                "the hooks of the namespace `{namespace}` are functions of `{name}` {version}, but the namespace is the hooks crate `{}` {}'s",
                hooks.package_name, hooks.package_version
            )));
        }
        let declared_krs_hooks = hooks
            .krs_hooks_manifest
            .as_deref()
            .and_then(Path::parent)
            .ok_or_else(|| {
                CommandError::InvalidRequest(format!(
                    "the hooks crate `{}` does not depend on krs-hooks, so it has no hook function to build a module of",
                    hooks.package_name
                ))
            })?;
        let patches = match runtime {
            Some(runtime) => extract_runtime_patches(
                metadata,
                &[hooks.cargo_package_id.as_str()],
                runtime,
                "krs-hooks",
            )?,
            None => RuntimePatches::default(),
        };
        let krs_hooks = runtime
            .and_then(|runtime| runtime.crate_manifest("krs-hooks"))
            .and_then(Path::parent)
            .unwrap_or(declared_krs_hooks);
        let patched_to_path = if patches.is_empty() {
            BTreeSet::new()
        } else {
            runtime
                .into_iter()
                .flat_map(|runtime| runtime.workspace_crates.keys().cloned())
                .chain(patches.patched_crate_names().map(str::to_owned))
                .collect()
        };
        let directory = hooks.manifest_path.parent().ok_or_else(|| {
            CommandError::InvalidMetadata(format!(
                "manifest path `{}` has no parent directory",
                hooks.manifest_path.display()
            ))
        })?;
        Ok(Self {
            namespace,
            package: &hooks.package_name,
            directory,
            library: &hooks.library_name,
            krs_hooks,
            entries: &served.entries,
            seed_lock,
            patches,
            patched_to_path,
        })
    }

    /// Writes the wrapper into `wrapper`, builds it ([`build_module`]), and records the
    /// normalized seed-lock snapshot for the packages actually present in `wrapper/Cargo.lock`.
    fn build(&self, wrapper: &Path) -> Result<HookModule, CommandError> {
        self.write_wrapper(wrapper)?;
        let module = build_module(self.namespace, wrapper)?;
        self.record_seed_snapshot(wrapper)?;
        Ok(module)
    }

    fn record_seed_snapshot(&self, wrapper: &Path) -> Result<(), CommandError> {
        let Some(seed_lock) = self.seed_lock else {
            return Ok(());
        };
        let lock = wrapper.join("Cargo.lock");
        let Ok(existing) = fs::read(&lock) else {
            return Ok(());
        };
        let seed = fs::read(seed_lock).map_err(|source| io_error(seed_lock, source))?;
        if let Some(snapshot) =
            normalized_seed_snapshot(&existing, &seed, &self.patched_to_path)
        {
            write_if_changed(&wrapper.join("krs-seed-snapshot.json"), &snapshot)?;
        }
        Ok(())
    }

    /// The wrapper's `Cargo.toml`: a `cdylib` in a workspace of its own, depending on the hooks
    /// crate by its library name (the first segment of every entry path) and on krs-hooks.
    fn manifest(&self) -> String {
        let mut manifest = format!(
            "# @generated by krs-cli: the hook module of the namespace {namespace}, over the hooks\n\
             # crate `{package}`. Built by krs with the flags and remaps of its hooks_build.rs.\n\
             [package]\n\
             name = \"{WRAPPER_PACKAGE}\"\n\
             version = \"0.0.0\"\n\
             edition = \"2024\"\n\
             publish = false\n\n\
             [lib]\n\
             crate-type = [\"cdylib\"]\n\
             path = \"src/lib.rs\"\n\n\
             [dependencies]\n\
             {library} = {{ package = {package_literal}, path = {directory} }}\n\
             {KRS_HOOKS_ALIAS} = {{ package = \"krs-hooks\", path = {krs_hooks} }}\n\n\
             [workspace]\n\n\
             [profile.{PROFILE}]\n",
            namespace = self.namespace,
            package = self.package,
            library = self.library,
            package_literal = toml_string(self.package),
            directory = toml_string(&self.directory.to_string_lossy()),
            krs_hooks = toml_string(&self.krs_hooks.to_string_lossy()),
        );
        for (key, value) in PROFILE_SETTINGS {
            manifest.push_str(key);
            manifest.push_str(" = ");
            manifest.push_str(value);
            manifest.push('\n');
        }
        if !self.patches.is_empty() {
            manifest.push_str(&render_patch_sections(&self.patches));
        }
        manifest
    }

    /// The wrapper's `src/lib.rs`: the module's one provider over the entries, and the guest
    /// glue's exports over it.
    fn library_source(&self) -> Result<String, CommandError> {
        let mut entries = String::new();
        for (name, path) in self.entries {
            let segments = path.split("::").collect::<Vec<_>>();
            let well_formed = segments.len() >= 2
                && segments[0] == self.library
                && segments
                    .iter()
                    .all(|segment| valid_identifier_segment(segment));
            if !well_formed {
                return Err(CommandError::InvalidRequest(format!(
                    "the hook `{}.{name}` names the function `{path}`, which is not a path from the hooks crate `{}`'s root",
                    self.namespace, self.library
                )));
            }
            entries.push_str("            <::");
            entries.push_str(path);
            entries.push_str(" as ::");
            entries.push_str(KRS_HOOKS_ALIAS);
            entries.push_str("::module::HookModuleFn>::fn_entry,\n");
        }
        Ok(format!(
            "//! @generated by krs-cli: the hook module of the namespace `{namespace}`, over the hooks\n\
             //! crate `{package}`: one provider serving the entries the definition names.\n\n\
             fn provider() -> ::{KRS_HOOKS_ALIAS}::module::k_rust_hooks::FnProvider {{\n    \
                 ::{KRS_HOOKS_ALIAS}::module::provider(\n        \
                     {provider},\n        \
                     {namespace_literal},\n        \
                     [\n{entries}        ],\n    \
                 )\n\
             }}\n\n\
             ::{KRS_HOOKS_ALIAS}::module::k_rust_hooks_guest::export_hook_module!(provider);\n",
            namespace = self.namespace,
            package = self.package,
            provider = rust_string(self.package),
            namespace_literal = rust_string(self.namespace),
        ))
    }

    /// Writes the wrapper package into `wrapper`, leaving a file whose bytes are already right
    /// untouched (so Cargo does not rebuild an unchanged module), and seeds its lock file.
    fn write_wrapper(&self, wrapper: &Path) -> Result<(), CommandError> {
        let marker = wrapper.join(".krs-hook-module");
        if wrapper.exists() {
            let empty = fs::read_dir(wrapper)
                .map_err(|source| io_error(wrapper, source))?
                .next()
                .is_none();
            if !empty && fs::read_to_string(&marker).ok().as_deref() != Some(MARKER) {
                return Err(CommandError::UnsafeOutput(wrapper.to_path_buf()));
            }
        }
        fs::create_dir_all(wrapper.join("src")).map_err(|source| io_error(wrapper, source))?;
        write_if_changed(&marker, MARKER.as_bytes())?;
        write_if_changed(&wrapper.join("Cargo.toml"), self.manifest().as_bytes())?;
        write_if_changed(
            &wrapper.join("src/lib.rs"),
            self.library_source()?.as_bytes(),
        )?;
        // For a person building the wrapper by hand; krs selects the toolchain itself.
        write_if_changed(
            &wrapper.join("rust-toolchain.toml"),
            format!(
                "[toolchain]\nchannel = \"{TOOLCHAIN}\"\ntargets = [\"{TARGET}\"]\nprofile = \"minimal\"\n"
            )
            .as_bytes(),
        )?;
        // Seed the wrapper's lock from the workspace lock when missing, or when the normalized
        // seed-lock snapshot for packages in `wrapper/Cargo.lock` changed. Unrelated workspace
        // crates changing in `Cargo.lock` (even introducing a second version of a shared crate,
        // or editing workspace dev-dependencies) leave `wrapper/Cargo.lock` untouched.
        if let Some(seed_lock) = self.seed_lock {
            let seed = fs::read(seed_lock).map_err(|source| io_error(seed_lock, source))?;
            let lock = wrapper.join("Cargo.lock");
            let snapshot_path = wrapper.join("krs-seed-snapshot.json");
            let matches = fs::read(&lock)
                .ok()
                .zip(fs::read(&snapshot_path).ok())
                .and_then(|(existing, recorded)| {
                    normalized_seed_snapshot(&existing, &seed, &self.patched_to_path)
                        .map(|current| current == recorded)
                })
                .unwrap_or(false);
            if !matches {
                write_if_changed(&lock, &seed)?;
                let _ = fs::remove_file(&snapshot_path);
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, serde::Serialize)]
struct NormalizedSeedEntry {
    name: String,
    version: String,
    source: Option<String>,
    checksum: Option<String>,
    dependencies: Vec<String>,
}

/// Builds a canonical snapshot of the workspace `seed` lock's entries for the exact
/// `(name, version, source)` packages present in `wrapper_lock` (skipping packages absent from
/// `seed`, such as `krs-hook-module-wrapper`).
///
/// For crate names in `patched_to_path` whose `wrapper_lock` entry has `source = None` (redirected
/// onto the installed local `k-rust` checkout via `[patch.*]`), the strict `source` match against
/// `seed` is relaxed so `krs-seed-snapshot.json` stays valid instead of reseeding
/// `wrapper/Cargo.lock` on every run.
///
/// Each dependency string in `seed` is normalized against `seed`'s own package table (`"syn"` ->
/// `"syn 2.0.119"` when unique) so an unrelated workspace member pulling a second version of a
/// crate does not falsely shift dependency strings, while adding, removing, or bumping any
/// dependency of the hook crate or its transitive closure changes the snapshot and triggers a
/// reseed. Returns `None` if either lockfile is unparseable or if any non-patched package from
/// `wrapper_lock` whose name exists in `seed` no longer has its `(name, version, source)` entry in
/// `seed`.
fn normalized_seed_snapshot(
    wrapper_lock: &[u8],
    seed: &[u8],
    patched_to_path: &BTreeSet<String>,
) -> Option<Vec<u8>> {
    let wrapper_pkgs = parse_lock_packages(wrapper_lock)?;
    let seed_pkgs = parse_lock_packages(seed)?;

    let mut seed_by_key: BTreeMap<(&str, &str, Option<&str>), &RawLockPackage> = BTreeMap::new();
    let mut seed_by_name: BTreeMap<&str, Vec<&RawLockPackage>> = BTreeMap::new();
    let mut seed_versions_by_name: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for pkg in &seed_pkgs {
        seed_by_key.insert(
            (pkg.name.as_str(), pkg.version.as_str(), pkg.source.as_deref()),
            pkg,
        );
        seed_by_name.entry(pkg.name.as_str()).or_default().push(pkg);
        seed_versions_by_name
            .entry(pkg.name.as_str())
            .or_default()
            .insert(pkg.version.as_str());
    }

    let mut entries = Vec::new();
    for wpkg in &wrapper_pkgs {
        let Some(candidates) = seed_by_name.get(wpkg.name.as_str()) else {
            continue;
        };
        let key = (
            wpkg.name.as_str(),
            wpkg.version.as_str(),
            wpkg.source.as_deref(),
        );
        let matched: Vec<&RawLockPackage> = if let Some(spkg) = seed_by_key.get(&key) {
            vec![*spkg]
        } else if wpkg.source.is_none() && patched_to_path.contains(wpkg.name.as_str()) {
            let same_version: Vec<&RawLockPackage> = candidates
                .iter()
                .copied()
                .filter(|pkg| pkg.version == wpkg.version)
                .collect();
            if same_version.is_empty() {
                candidates.clone()
            } else {
                same_version
            }
        } else {
            return None;
        };
        for spkg in matched {
            let mut deps = spkg
                .dependencies
                .iter()
                .map(|dep| normalize_dep_spec(dep, &seed_versions_by_name))
                .collect::<Vec<_>>();
            deps.sort();
            entries.push(NormalizedSeedEntry {
                name: spkg.name.clone(),
                version: spkg.version.clone(),
                source: spkg.source.clone(),
                checksum: spkg.checksum.clone(),
                dependencies: deps,
            });
        }
    }
    entries.sort();
    entries.dedup();
    serde_json::to_vec(&entries).ok()
}

fn normalize_dep_spec(dep: &str, versions_by_name: &BTreeMap<&str, BTreeSet<&str>>) -> String {
    let mut parts = dep.split_whitespace();
    let Some(name) = parts.next() else {
        return dep.to_owned();
    };
    if parts.next().is_some() {
        // Already version-qualified (e.g. `"syn 2.0.119"` or `"syn 2.0.119 (registry+...)"`).
        return dep.to_owned();
    }
    if let Some(versions) = versions_by_name.get(name)
        && versions.len() == 1
        && let Some(only) = versions.iter().next()
    {
        return format!("{name} {only}");
    }
    dep.to_owned()
}

struct RawLockPackage {
    name: String,
    version: String,
    source: Option<String>,
    checksum: Option<String>,
    dependencies: Vec<String>,
}

fn parse_lock_packages(bytes: &[u8]) -> Option<Vec<RawLockPackage>> {
    let text = std::str::from_utf8(bytes).ok()?;
    let doc: toml_edit::Document<String> = text.parse().ok()?;
    let packages = doc.get("package")?.as_array_of_tables()?;
    let mut out = Vec::new();
    for table in packages.iter() {
        let name = table.get("name")?.as_str()?.to_owned();
        let version = table.get("version")?.as_str()?.to_owned();
        let source = table
            .get("source")
            .and_then(toml_edit::Item::as_str)
            .map(str::to_owned);
        let checksum = table
            .get("checksum")
            .and_then(toml_edit::Item::as_str)
            .map(str::to_owned);
        let dependencies = table
            .get("dependencies")
            .and_then(toml_edit::Item::as_array)
            .map(|array| {
                array
                    .iter()
                    .filter_map(toml_edit::Value::as_str)
                    .map(str::to_owned)
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        out.push(RawLockPackage {
            name,
            version,
            source,
            checksum,
            dependencies,
        });
    }
    Some(out)
}

/// Builds the wrapper package in `wrapper` for [`TARGET`] with the module recipe of the
/// [module documentation](self), strips it, and names it.
fn build_module(namespace: &str, wrapper: &Path) -> Result<HookModule, CommandError> {
    let release = toolchain_release()?;
    if release != TOOLCHAIN {
        return Err(CommandError::InvalidRequest(format!(
            "a hook module is built with Rust {TOOLCHAIN}, but `rustc` under RUSTUP_TOOLCHAIN={TOOLCHAIN} is {release}; install it with `rustup toolchain install {TOOLCHAIN} --target {TARGET}`"
        )));
    }
    let sysroot = toolchain_output("hook module toolchain sysroot", &["--print", "sysroot"])?;
    let target = wrapper.join("target");
    let manifest = wrapper.join("Cargo.toml");

    let mut metadata = toolchain_cargo();
    metadata
        .current_dir(wrapper)
        .args(["metadata", "--format-version", "1", "--manifest-path"])
        .arg(&manifest);
    let output = crate::process::run("hook module wrapper metadata", &mut metadata)?;
    let graph = CargoMetadata::from_json(&output.stdout).map_err(CommandError::Metadata)?;

    let mut remaps = Vec::<(PathBuf, String)>::new();
    for package in graph
        .packages
        .iter()
        .filter(|package| package.source.is_none())
    {
        if let Some(directory) = Path::new(&package.manifest_path).parent() {
            push_both_forms(
                &mut remaps,
                directory,
                &format!("/krs-hook-module/{}-{}", package.name, package.version),
            );
        }
    }
    push_both_forms(&mut remaps, &home("CARGO_HOME", ".cargo")?, "/cargo");
    push_both_forms(&mut remaps, &home("RUSTUP_HOME", ".rustup")?, "/rustup");
    push_both_forms(&mut remaps, Path::new(&sysroot), "/rustc-sysroot");
    push_both_forms(&mut remaps, &target, "/target");
    let rustflags = encoded_rustflags(&remaps)?;

    let mut build = toolchain_cargo();
    build
        .current_dir(wrapper)
        .env("CARGO_TARGET_DIR", &target)
        .env("CARGO_ENCODED_RUSTFLAGS", rustflags)
        .env("CARGO_INCREMENTAL", "0")
        .args(["build", "--locked", "--lib", "--manifest-path"])
        .arg(&manifest)
        .args(["--target", TARGET, "--profile", PROFILE]);
    for (key, value) in PROFILE_SETTINGS {
        build
            .arg("--config")
            .arg(format!("profile.{PROFILE}.{key}={value}"));
    }
    crate::process::run("hook module build", &mut build)?;

    let artifact = target.join(TARGET).join(PROFILE).join(WRAPPER_ARTIFACT);
    let bytes = fs::read(&artifact).map_err(|source| io_error(&artifact, source))?;
    let bytes = strip_custom_sections(&bytes).map_err(|defect| {
        CommandError::InvalidRequest(format!(
            "the hook module built at `{}` is not a WebAssembly module: {defect}",
            artifact.display()
        ))
    })?;
    let stripped = wrapper.join("module.wasm");
    write_if_changed(&stripped, &bytes)?;
    let sha256 = format!("{:x}", Sha256::digest(&bytes));
    Ok(HookModule {
        namespace: namespace.to_owned(),
        bytes,
        sha256,
        #[cfg(feature = "kink")]
        path: stripped,
    })
}

/// A command of the rustup proxy `program` that runs [`TOOLCHAIN`] whatever toolchain the
/// environment selects, with no compiler wrapper and no inherited compiler or rustflags.
fn toolchain_command(program: &str) -> Command {
    let mut command = Command::new(program);
    command
        .env("RUSTUP_TOOLCHAIN", TOOLCHAIN)
        .env("RUSTC_WRAPPER", "")
        .env("CARGO_BUILD_RUSTC_WRAPPER", "")
        .env("RUSTC_WORKSPACE_WRAPPER", "")
        .env("CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER", "")
        .env_remove("RUSTC")
        .env_remove("CARGO_BUILD_RUSTC")
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_BUILD_RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("CARGO_TARGET_DIR")
        .env_remove("CARGO_BUILD_TARGET_DIR")
        .env_remove("CARGO_RESOLVER_LOCKFILE_PATH");
    command
}

/// [`toolchain_command`] of `cargo`, which runs the toolchain's `rustc` through the proxy too
/// (a `build.rustc` of a Cargo configuration in scope is overridden).
fn toolchain_cargo() -> Command {
    let mut command = toolchain_command("cargo");
    command.args(["--config", "build.rustc=\"rustc\""]);
    command
}

/// The output of `rustc args` under [`toolchain_command`], trimmed.
fn toolchain_output(stage: &'static str, args: &[&str]) -> Result<String, CommandError> {
    let output = crate::process::run(stage, toolchain_command("rustc").args(args))?;
    String::from_utf8(output.stdout)
        .map(|text| text.trim().to_owned())
        .map_err(|_| CommandError::InvalidMetadata(format!("{stage}: output is not UTF-8")))
}

/// The `release:` of `rustc -vV` under [`toolchain_command`]: what the build will run.
fn toolchain_release() -> Result<String, CommandError> {
    let verbose = toolchain_output("hook module toolchain", &["-vV"])?;
    verbose
        .lines()
        .find_map(|line| line.strip_prefix("release: "))
        .map(str::to_owned)
        .ok_or_else(|| CommandError::InvalidMetadata("rustc -vV omitted its release".to_owned()))
}

/// The directory `variable` names, or `default` in the home directory when it is unset: where
/// Cargo and rustup look.
fn home(variable: &str, default: &str) -> Result<PathBuf, CommandError> {
    let given = std::env::var_os(variable)
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME")
                .filter(|value| !value.is_empty())
                .map(|home| PathBuf::from(home).join(default))
        })
        .ok_or_else(|| {
            CommandError::InvalidRequest(format!(
                "neither {variable} nor HOME is set, so the hook module build cannot remap {variable}"
            ))
        })?;
    if given.is_absolute() {
        return Ok(given);
    }
    let current = std::env::current_dir().map_err(|source| io_error(&given, source))?;
    Ok(current.join(given))
}

/// Remaps `path` to `to`, both as given and with its symlinks resolved when that differs: a
/// compiler input may be named either way.
fn push_both_forms(remaps: &mut Vec<(PathBuf, String)>, path: &Path, to: &str) {
    remaps.push((path.to_path_buf(), to.to_owned()));
    if let Ok(resolved) = fs::canonicalize(path)
        && resolved != path
    {
        remaps.push((resolved, to.to_owned()));
    }
}

/// `CARGO_ENCODED_RUSTFLAGS` (`0x1f`-separated, so a path may hold a space) of the module build:
/// the module cfg and the remaps.
///
/// rustc applies the last matching `--remap-path-prefix`, so the remaps are ordered by the
/// length of their prefix: of two nested prefixes, the longer (a target directory inside a
/// package directory) is the one applied to a path under both.
fn encoded_rustflags(remaps: &[(PathBuf, String)]) -> Result<OsString, CommandError> {
    let mut remaps = remaps
        .iter()
        .map(|(from, to)| {
            from.to_str()
                .map(|from| (from.trim_end_matches('/').to_owned(), to.as_str()))
                .ok_or_else(|| {
                    CommandError::InvalidRequest(format!(
                        "the hook module build remaps `{}`, which is not UTF-8",
                        from.display()
                    ))
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    remaps.sort_by(|(left, _), (right, _)| left.len().cmp(&right.len()).then(left.cmp(right)));
    remaps.dedup();
    let mut flags = vec!["--cfg".to_owned(), "krs_hook_module".to_owned()];
    flags.extend(
        remaps
            .into_iter()
            .map(|(from, to)| format!("--remap-path-prefix={from}={to}")),
    );
    Ok(flags.join("\u{1f}").into())
}

/// `bytes`, a WebAssembly module, without its custom sections (`wasm-tools strip --all`): the
/// header and every other section in order, each section's size written in its shortest LEB128
/// form, as a module encoder writes it.
///
/// # Errors
///
/// What makes `bytes` not a module's section sequence: a wrong header, a truncated size or
/// payload.
pub(crate) fn strip_custom_sections(bytes: &[u8]) -> Result<Vec<u8>, String> {
    const HEADER: [u8; 8] = *b"\0asm\x01\0\0\0";
    if bytes.get(..8) != Some(HEADER.as_slice()) {
        return Err("it does not begin with the header of a version 1 module".to_owned());
    }
    let mut stripped = HEADER.to_vec();
    let mut at = 8;
    while at < bytes.len() {
        let id = bytes[at];
        let (size, read) = read_u32_leb128(&bytes[at + 1..])
            .ok_or_else(|| format!("the section at offset {at} has a malformed size"))?;
        let start = at + 1 + read;
        let end = usize::try_from(size)
            .ok()
            .and_then(|size| start.checked_add(size))
            .filter(|end| *end <= bytes.len())
            .ok_or_else(|| format!("the section at offset {at} runs past the end"))?;
        if id != 0 {
            stripped.push(id);
            write_u32_leb128(&mut stripped, size);
            stripped.extend_from_slice(&bytes[start..end]);
        }
        at = end;
    }
    Ok(stripped)
}

/// The unsigned LEB128 `u32` at the start of `bytes` and the number of bytes it takes (at most
/// five), or `None` when it is truncated or exceeds `u32`.
fn read_u32_leb128(bytes: &[u8]) -> Option<(u32, usize)> {
    let mut value = 0_u32;
    for (index, byte) in bytes.iter().take(5).enumerate() {
        let low = u32::from(byte & 0x7f);
        if index == 4 && low > 0x0f {
            return None;
        }
        value |= low << (7 * index);
        if byte & 0x80 == 0 {
            return Some((value, index + 1));
        }
    }
    None
}

fn write_u32_leb128(output: &mut Vec<u8>, mut value: u32) {
    loop {
        let low = u8::try_from(value & 0x7f).unwrap_or_default();
        value >>= 7;
        if value == 0 {
            output.push(low);
            return;
        }
        output.push(low | 0x80);
    }
}

fn write_if_changed(path: &Path, bytes: &[u8]) -> Result<(), CommandError> {
    match fs::read(path) {
        Ok(existing) if existing == bytes => return Ok(()),
        Ok(_) => {}
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(source) => return Err(io_error(path, source)),
    }
    fs::write(path, bytes).map_err(|source| io_error(path, source))
}

fn io_error(path: &Path, source: io::Error) -> CommandError {
    CommandError::Io {
        path: path.to_path_buf(),
        source,
    }
}

/// `value` as a TOML basic string.
fn toml_string(value: &str) -> String {
    toml_edit::Value::from(value).to_string()
}

/// `value` as a Rust string literal.
fn rust_string(value: &str) -> String {
    format!("{value:?}")
}

#[cfg(test)]
mod tests;
