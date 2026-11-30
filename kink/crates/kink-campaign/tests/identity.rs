//! kink's semantics identity (packet CACHE-ID): every versioned constant of every workspace
//! member is either a component of the identity or listed outside it with a reason, and the
//! identity is the object every store keys on. Packet CACHE-ID-fix-1 (CACHE-ID review 1 minors 1
//! and 3): the scan parses the sources (syn), so it sees `static` items, items inside blocks and
//! `impl`s, raw strings and any literal text; it reads the members from the workspace's
//! Cargo.toml. Since kink is a part of k-rust's workspace (merge packet M-1), the workspace is
//! k-rust's, the scan reads its kink members, and the k-rust revision is the in-repo k-rust's
//! version.

use kink_campaign::identity::{
    KINK_IDENTITY, OUTSIDE_IDENTITY, build_identity_of, identity_difference, kink_build,
    kink_identity, writer_difference, z3_build, z3_difference,
};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::visit::Visit;

/// The value of a `const` or `static` item, as far as the scan reads it.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Written {
    /// A string literal (raw or not), unescaped.
    Str(String),
    /// An integer literal, its digits.
    Int(String),
    /// A path: another constant's name (its last segment).
    Alias(String),
    /// Anything else (a call, a macro such as `concat!`, a struct, ...).
    Other,
}

/// A `const` or `static` item: whether its type is `&str`, and its value.
#[derive(Clone, Debug)]
struct Item {
    is_str: bool,
    value: Written,
}

/// Every `const` and `static` item of every member: `(package, NAME) -> Item`. Items of one
/// name in one package (for example in two test modules) keep the first; the classification is
/// by name.
type Items = BTreeMap<(String, String), Item>;

fn rust_files(directory: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            rust_files(&path, files);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            files.push(path);
        }
    }
}

/// The root of k-rust's workspace, of which kink's crates are members (`kink/crates/*`).
fn workspace() -> PathBuf {
    kink_patch::repo::repo_root().to_path_buf()
}

fn cargo_toml(path: &Path) -> toml::Table {
    toml::from_str(&fs::read_to_string(path).unwrap()).unwrap()
}

/// `(package name, directory)` of every kink member of the workspace (a member under `kink/`),
/// from its Cargo.toml: a member written `DIR/*` is every directory of `DIR` with a Cargo.toml.
fn members() -> Vec<(String, PathBuf)> {
    let root = cargo_toml(&workspace().join("Cargo.toml"));
    let mut directories = Vec::new();
    for member in root["workspace"]["members"].as_array().unwrap() {
        let member = member.as_str().unwrap();
        if !member.starts_with("kink/") {
            continue;
        }
        match member.strip_suffix("/*") {
            Some(parent) => {
                for entry in fs::read_dir(workspace().join(parent)).unwrap() {
                    let directory = entry.unwrap().path();
                    if directory.join("Cargo.toml").is_file() {
                        directories.push(directory);
                    }
                }
            }
            None => directories.push(workspace().join(member)),
        }
    }
    let mut members = directories
        .into_iter()
        .map(|directory| {
            let package = cargo_toml(&directory.join("Cargo.toml"));
            (
                package["package"]["name"].as_str().unwrap().to_owned(),
                directory,
            )
        })
        .collect::<Vec<_>>();
    members.sort();
    members
}

fn written(expr: &syn::Expr) -> Written {
    match expr {
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(literal),
            ..
        }) => Written::Str(literal.value()),
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Int(literal),
            ..
        }) => Written::Int(literal.base10_digits().to_owned()),
        syn::Expr::Path(path) => Written::Alias(
            path.path
                .segments
                .last()
                .map(|segment| segment.ident.to_string())
                .unwrap_or_default(),
        ),
        syn::Expr::Group(group) => written(&group.expr),
        syn::Expr::Paren(paren) => written(&paren.expr),
        _ => Written::Other,
    }
}

fn is_str(ty: &syn::Type) -> bool {
    matches!(ty, syn::Type::Reference(reference)
        if matches!(&*reference.elem, syn::Type::Path(path) if path.path.is_ident("str")))
}

struct Collector<'a> {
    package: &'a str,
    items: &'a mut Items,
}

impl Collector<'_> {
    fn add(&mut self, name: &syn::Ident, ty: &syn::Type, expr: &syn::Expr) {
        self.items
            .entry((self.package.to_owned(), name.to_string()))
            .or_insert(Item {
                is_str: is_str(ty),
                value: written(expr),
            });
    }
}

impl<'ast> Visit<'ast> for Collector<'_> {
    fn visit_item_const(&mut self, item: &'ast syn::ItemConst) {
        self.add(&item.ident, &item.ty, &item.expr);
        syn::visit::visit_item_const(self, item);
    }
    fn visit_item_static(&mut self, item: &'ast syn::ItemStatic) {
        self.add(&item.ident, &item.ty, &item.expr);
        syn::visit::visit_item_static(self, item);
    }
    fn visit_impl_item_const(&mut self, item: &'ast syn::ImplItemConst) {
        self.add(&item.ident, &item.ty, &item.expr);
        syn::visit::visit_impl_item_const(self, item);
    }
    fn visit_trait_item_const(&mut self, item: &'ast syn::TraitItemConst) {
        if let Some((_, expr)) = &item.default {
            self.add(&item.ident, &item.ty, expr);
        }
        syn::visit::visit_trait_item_const(self, item);
    }
}

/// Every `const` and `static` item of every member's `src/` (and `build.rs`), parsed.
fn items() -> Items {
    let mut items = Items::new();
    for (package, directory) in members() {
        let mut files = Vec::new();
        rust_files(&directory.join("src"), &mut files);
        let build = directory.join("build.rs");
        if build.is_file() {
            files.push(build);
        }
        for file in files {
            let syntax = syn::parse_file(&fs::read_to_string(&file).unwrap())
                .unwrap_or_else(|e| panic!("{}: {e}", file.display()));
            Collector {
                package: &package,
                items: &mut items,
            }
            .visit_file(&syntax);
        }
    }
    items
}

/// A name that looks versioned: it ends in `_VERSION` or `_DOMAIN`.
fn versioned_name(name: &str) -> bool {
    name.ends_with("_VERSION") || name.ends_with("_DOMAIN")
}

/// A literal that ends in a version: `/v<N>`, `/v<N>.<M>...` or `-v<N>`.
fn versioned_literal(literal: &str) -> bool {
    let digits = |text: &str| !text.is_empty() && text.chars().all(|c| c.is_ascii_digit());
    let dotted = literal
        .rsplit_once("/v")
        .is_some_and(|(_, rest)| rest.split('.').all(digits));
    let dashed = literal
        .rsplit_once("-v")
        .is_some_and(|(_, rest)| digits(rest));
    dotted || dashed
}

/// The versioned items: a versioned-looking name, a string value ending in a version, or a value
/// that names another versioned item (an alias, followed to its end).
fn versioned(items: &Items) -> BTreeSet<(String, String)> {
    let mut versioned = items
        .iter()
        .filter(|((_, name), item)| {
            versioned_name(name)
                || matches!(&item.value, Written::Str(literal) if versioned_literal(literal))
        })
        .map(|(id, _)| id.clone())
        .collect::<BTreeSet<_>>();
    loop {
        let names = versioned
            .iter()
            .map(|(_, name)| name.clone())
            .collect::<BTreeSet<_>>();
        let aliases = items
            .iter()
            .filter(|(id, item)| {
                !versioned.contains(*id)
                    && matches!(&item.value, Written::Alias(target)
                        if names.contains(target) || versioned_name(target))
            })
            .map(|(id, _)| id.clone())
            .collect::<Vec<_>>();
        if aliases.is_empty() {
            return versioned;
        }
        versioned.extend(aliases);
    }
}

/// The directories of the path dependencies (normal and build, and dev when `with_dev`, of every
/// target, optional ones included) a crate's manifest names, a `workspace = true` one through the workspace's `[workspace.dependencies]`.
fn path_dependencies(directory: &Path, with_dev: bool) -> Vec<PathBuf> {
    let workspace_table = cargo_toml(&workspace().join("Cargo.toml"));
    let shared = workspace_table["workspace"]["dependencies"]
        .as_table()
        .unwrap();
    let package = cargo_toml(&directory.join("Cargo.toml"));
    let mut tables = Vec::new();
    for kind in ["dependencies", "dev-dependencies", "build-dependencies"] {
        if kind == "dev-dependencies" && !with_dev {
            continue;
        }
        tables.extend(package.get(kind).and_then(toml::Value::as_table));
        for target in package
            .get("target")
            .and_then(toml::Value::as_table)
            .into_iter()
            .flatten()
        {
            tables.extend(target.1.get(kind).and_then(toml::Value::as_table));
        }
    }
    let mut paths = Vec::new();
    for table in tables {
        for (name, dependency) in table {
            if let Some(path) = dependency.get("path").and_then(toml::Value::as_str) {
                paths.push(directory.join(path));
            } else if dependency.get("workspace").and_then(toml::Value::as_bool) == Some(true)
                && let Some(path) = shared
                    .get(name)
                    .and_then(|shared| shared.get("path"))
                    .and_then(toml::Value::as_str)
            {
                paths.push(workspace().join(path));
            }
        }
    }
    paths
}

/// The source digest a test binary's `KINK_REPO_ROOT` guard compares (`kink_patch::repo`)
/// covers `kink/crates/` and the crates `LINKED_CRATES` names, which are exactly the crates
/// outside kink that a kink crate is built from: the path dependencies of the kink crates
/// (normal, build and dev) and theirs (normal and build; a dev-dependency of k-rust is not linked
/// into kink), transitively.
#[test]
fn the_guards_source_digest_covers_exactly_the_crates_kink_is_built_from() {
    let root = workspace().canonicalize().unwrap();
    let kink = root.join("kink/crates");
    let mut seen = BTreeSet::new();
    let mut queue: Vec<PathBuf> = members()
        .into_iter()
        .map(|(_, directory)| directory)
        .collect();
    while let Some(directory) = queue.pop() {
        let directory = directory.canonicalize().unwrap();
        if !seen.insert(directory.clone()) {
            continue;
        }
        let in_kink = directory.parent() == Some(kink.as_path());
        queue.extend(path_dependencies(&directory, in_kink));
    }
    let linked: BTreeSet<String> = seen
        .iter()
        .filter(|directory| directory.parent() != Some(kink.as_path()))
        .map(|directory| {
            directory
                .strip_prefix(&root)
                .unwrap()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    let listed: BTreeSet<String> = kink_patch::repo::LINKED_CRATES
        .iter()
        .map(|path| (*path).to_owned())
        .collect();
    assert_eq!(
        listed, linked,
        "LINKED_CRATES of kink/crates/kink-patch/build/source_digest.rs is not the closure"
    );
}

#[test]
fn the_scan_sees_every_shape_of_a_version() {
    let source = r##"
        static STATIC_VERSION: &str = "kink/x/v1";
        const ALIAS: &str = OTHER_DOMAIN;
        const CONCAT_VERSION: &str = concat!("kink/", "v1");
        const DOTTED: &str = "kink/x/v1.1";
        const DASHED: &str = "kink-x-v2";
        const RAW: &str = r"kink/x/v2";
        const SEMI: &str = "a;b/v3";
        const NUMERIC_VERSION: u64 = 3;
        const PLAIN: &str = "kink/x/vector";
        impl X { const IMPL_DOMAIN: &str = "kink/impl/v1"; }
        fn f() { const INNER: &str = "kink/inner/v4"; }
    "##;
    let mut items = Items::new();
    Collector {
        package: "probe",
        items: &mut items,
    }
    .visit_file(&syn::parse_file(source).unwrap());
    let found = versioned(&items)
        .into_iter()
        .map(|(_, name)| name)
        .collect::<Vec<_>>();
    assert_eq!(
        found,
        [
            "ALIAS",
            "CONCAT_VERSION",
            "DASHED",
            "DOTTED",
            "IMPL_DOMAIN",
            "INNER",
            "NUMERIC_VERSION",
            "RAW",
            "SEMI",
            "STATIC_VERSION",
        ]
    );
    assert_eq!(
        items[&("probe".to_owned(), "SEMI".to_owned())].value,
        Written::Str("a;b/v3".into())
    );
    assert_eq!(
        items[&("probe".to_owned(), "CONCAT_VERSION".to_owned())].value,
        Written::Other
    );
}

#[test]
fn every_versioned_constant_is_in_the_identity_or_listed_outside_it() {
    let items = items();
    let inside = KINK_IDENTITY
        .iter()
        .map(|c| (c.krate.to_owned(), c.constant.to_owned()))
        .collect::<BTreeSet<_>>();
    let outside = OUTSIDE_IDENTITY
        .iter()
        .map(|c| (c.krate.to_owned(), c.constant.to_owned()))
        .collect::<BTreeSet<_>>();
    assert_eq!(
        inside.len(),
        KINK_IDENTITY.len(),
        "a component is named twice"
    );
    assert_eq!(
        outside.len(),
        OUTSIDE_IDENTITY.len(),
        "an exemption is listed twice"
    );
    assert!(inside.is_disjoint(&outside));
    let keys = KINK_IDENTITY.iter().map(|c| c.key).collect::<BTreeSet<_>>();
    assert_eq!(keys.len(), KINK_IDENTITY.len(), "a key is used twice");
    let versioned = versioned(&items);
    // Every versioned constant is classified. A failure here is a new version constant: add it
    // to KINK_IDENTITY when its change can change a verdict, else to OUTSIDE_IDENTITY with the
    // reason it cannot (naming the path that checks it).
    let unclassified = versioned
        .iter()
        .filter(|id| !inside.contains(*id) && !outside.contains(*id))
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(unclassified, Vec::<(String, String)>::new());
    // A versioned-looking name is written as a literal, so the scan and a reader see its value.
    let computed = items
        .iter()
        .filter(|((_, name), item)| {
            versioned_name(name) && !matches!(item.value, Written::Str(_) | Written::Int(_))
        })
        .map(|(id, _)| id.clone())
        .collect::<Vec<_>>();
    assert_eq!(computed, Vec::<(String, String)>::new());
    // Every listed constant exists, so neither list keeps a stale entry, and every component's
    // value is its constant's literal.
    for component in KINK_IDENTITY {
        let id = (component.krate.to_owned(), component.constant.to_owned());
        let item = items
            .get(&id)
            .unwrap_or_else(|| panic!("{id:?} is not a constant of its crate"));
        assert!(item.is_str, "{id:?}");
        if component.constant == "K_RUST_REVISION" {
            // Merge packet M-1: the k-rust revision is the in-repo k-rust's version, which
            // kink-native's build script reads (`env!`), not a literal;
            // the_k_rust_revision_is_the_in_repo_k_rust_version checks its value.
            assert_eq!(item.value, Written::Other, "{id:?}");
            continue;
        }
        assert_eq!(
            item.value,
            Written::Str(component.value.to_owned()),
            "{id:?}"
        );
    }
    for exemption in OUTSIDE_IDENTITY {
        let id = (exemption.krate.to_owned(), exemption.constant.to_owned());
        assert!(
            items.contains_key(&id),
            "{id:?} is not a constant of its crate"
        );
        assert!(versioned.contains(&id), "{id:?} is not versioned");
        assert!(!exemption.reason.is_empty(), "{id:?}");
    }
    // The scan sees the constants it must, so a broken scan cannot pass by finding nothing: the
    // version constants at the time of CACHE-ID, every member, and an alias.
    assert_eq!(
        members()
            .into_iter()
            .map(|(package, _)| package)
            .collect::<Vec<_>>(),
        [
            "kink-campaign",
            "kink-corpus",
            "kink-flow",
            "kink-native",
            "kink-patch",
            "kink-pattern",
        ]
    );
    for id in [
        ("kink-patch", "CLAIM_REMOVAL_VERSION"),
        ("kink-native", "DEFINITION_EXCLUSION_VERSION"),
        ("kink-native", "EXECUTION_REQUEST_VERSION"),
        ("kink-campaign", "CAMPAIGN_REPORT_VERSION"),
        ("kink-flow", "IMPLEMENTATION_ANSWER_VERSION"),
        ("kink-flow", "OUTCOME_CONTEXT_DOMAIN"),
        ("kink-flow", "EXECUTION_DIGEST_KIND"),
    ] {
        let id = (id.0.to_owned(), id.1.to_owned());
        assert!(versioned.contains(&id), "{id:?}");
    }
}

/// Merge packet M-1 (replacing CACHE-ID review 1 minor 3's snapshot check): kink builds against
/// the k-rust beside it, and the k-rust revision the semantics identity names is that k-rust's
/// package version. Every kink crate depends on the in-repo k-rust, and k-rust-backend is the
/// workspace's own.
#[test]
fn the_k_rust_revision_is_the_in_repo_k_rust_version() {
    let k_rust = cargo_toml(&workspace().join("crates/k-rust/Cargo.toml"));
    assert_eq!(
        kink_native::K_RUST_REVISION,
        k_rust["package"]["version"].as_str().unwrap()
    );
    let root = cargo_toml(&workspace().join("Cargo.toml"));
    assert_eq!(
        root["workspace"]["dependencies"]["k-rust-backend"]["path"].as_str(),
        Some("crates/k-rust-backend")
    );
    for (package, directory) in members() {
        let manifest = cargo_toml(&directory.join("Cargo.toml"));
        let path = manifest["dependencies"]["k-rust"]["path"].as_str().unwrap();
        assert_eq!(
            fs::canonicalize(directory.join(path)).unwrap(),
            fs::canonicalize(workspace().join("crates/k-rust")).unwrap(),
            "{package}"
        );
    }
}

/// Packet CACHE-ID-fix-1: the build identity is the executable's digest, an unreadable
/// executable has none, and a record is honoured only when it names this build; the reason
/// names both builds and the first identity component that differs.
#[test]
fn a_record_is_honoured_only_by_the_build_that_wrote_it() {
    let this = kink_build().unwrap();
    assert_eq!(
        build_identity_of(&std::env::current_exe().unwrap()),
        Ok(this)
    );
    assert!(build_identity_of(Path::new("/nonexistent/kink-build")).is_err());
    let identity = kink_identity();
    let build = Ok(this);
    assert_eq!(
        writer_difference(&json!(this.to_string()), &identity, &build),
        None
    );
    let other = kink_patch::sha256(b"another build").to_string();
    let reason = writer_difference(&json!(other), &identity, &build).unwrap();
    assert!(
        reason.contains(&other) && reason.contains(&this.to_string()),
        "{reason}"
    );
    assert!(
        reason.contains("its kink identity is this build's"),
        "{reason}"
    );
    let mut changed = identity.clone();
    changed["patch_admission"] = json!("kink-patch/patch-admission/v0");
    let reason = writer_difference(&json!(other), &changed, &build).unwrap();
    assert!(reason.contains("differs at `patch_admission`"), "{reason}");
    let reason = writer_difference(&json!(null), &identity, &build).unwrap();
    assert!(reason.contains("does not name"), "{reason}");
    let unknown = Err("cannot read the executable".to_owned());
    assert!(writer_difference(&json!(this.to_string()), &identity, &unknown).is_some());
    assert!(writer_difference(&json!(null), &identity, &unknown).is_some());
}

/// Under the Z3 profile a record is honoured only by a process on the Z3 build that decided it,
/// since the build identity does not cover a dynamically linked Z3: a record that names another
/// build, one that names none where the process has one, one that names one where the process
/// has none, and every record while the process's build cannot be named, are refused, and the
/// reason names both builds. This process's build is kink-native's `z3_build_value`, absent
/// without Z3.
#[test]
fn a_record_is_honoured_only_on_the_z3_build_that_decided_it() {
    assert_eq!(z3_build(), Ok(kink_native::z3_build_value()));
    let this = json!({"version": "5.3.3.0", "library_sha256": "aa".repeat(32)});
    let other = json!({"version": "5.3.3.0", "library_sha256": "bb".repeat(32)});
    let on_this = Ok(Some(this.clone()));
    assert_eq!(z3_difference(Some(&this), &on_this), None);
    assert_eq!(z3_difference(None, &Ok(None)), None);
    let reason = z3_difference(Some(&other), &on_this).unwrap();
    assert!(
        reason.contains(&"aa".repeat(32)) && reason.contains(&"bb".repeat(32)),
        "{reason}"
    );
    assert!(z3_difference(None, &on_this).is_some());
    assert!(z3_difference(Some(&this), &Ok(None)).is_some());
    let unnamed = Err(kink_native::UNNAMED_Z3_BUILD);
    assert_eq!(
        z3_difference(Some(&this), &unnamed).as_deref(),
        Some(kink_native::UNNAMED_Z3_BUILD)
    );
    assert!(z3_difference(None, &unnamed).is_some());
    // The process's own build honours what it decided.
    let build = z3_build();
    assert_eq!(
        z3_difference(kink_native::z3_build_value().as_ref(), &build),
        None
    );
}

#[test]
fn the_identity_is_an_object_of_its_components() {
    let identity = kink_identity();
    let object = identity.as_object().unwrap();
    assert_eq!(object.len(), KINK_IDENTITY.len());
    for component in KINK_IDENTITY {
        assert_eq!(
            object[component.key],
            json!(component.value),
            "{}",
            component.key
        );
    }
    assert_eq!(identity["k_rust_revision"], kink_native::K_RUST_REVISION);
    assert_eq!(
        identity["definition_exclusion"],
        kink_native::exclusion::DEFINITION_EXCLUSION_VERSION
    );
    // Re-pin L1-2-land: the one-sided kill rule is a component, and an identity written before
    // it (830c18e: every other component equal) differs at it.
    assert_eq!(identity["one_sided"], kink_campaign::ONE_SIDED_VERSION);
    let mut before = identity.clone();
    before.as_object_mut().unwrap().remove("one_sided");
    assert_eq!(identity_difference(&before).as_deref(), Some("one_sided"));
    // v3: a slot projecting the configuration without its uncompared cells distinguishes
    // one-sidedly too, so an identity written under v2 differs at the rule. v4: a run with a stop
    // gives one-sided evidence across its stages, so one written under v3 differs too. v5: the
    // cell projection reaches cells inside `?` and `*` cells, so one written under v4 differs.
    // v6: a run with a stop condition gives one-sided evidence, so one written under v5 differs.
    // v7 (FB45-KINK): the mutant's run is cut by a bound of polls, so one written under v6
    // differs. v8: a run stopped at open points gives one-sided evidence, so one written under
    // v7 differs. v9 (R1-UNDEF-REVERT): an undefined step's pre-step configuration is a one-sided
    // terminal as a stuck one is (t02 [ruling.kore] (3)), so one written under v8 differs.
    assert_eq!(
        kink_campaign::ONE_SIDED_VERSION,
        "kink-campaign/one-sided/v9"
    );
    for retired in [
        "kink-campaign/one-sided/v2",
        "kink-campaign/one-sided/v3",
        "kink-campaign/one-sided/v4",
        "kink-campaign/one-sided/v5",
        "kink-campaign/one-sided/v6",
        "kink-campaign/one-sided/v7",
    ] {
        let mut old = identity.clone();
        old["one_sided"] = retired.into();
        assert_eq!(identity_difference(&old).as_deref(), Some("one_sided"));
    }
    // The counted stop is a component: an identity written before it (every other component
    // equal) differs at it. v2: a run to the Nth stop event is one request, whose depth bound
    // bounds each whole path and whose work budget follows k-rust's exploration, so one written
    // under v1, which staged the run, differs too. v3: a stop may carry a condition, so one
    // written under v2 differs as well.
    assert_eq!(identity["stop"], kink_campaign::STOP_VERSION);
    assert_eq!(kink_campaign::STOP_VERSION, "kink-campaign/stop/v3");
    let mut before = identity.clone();
    before.as_object_mut().unwrap().remove("stop");
    assert_eq!(identity_difference(&before).as_deref(), Some("stop"));
    for retired in ["kink-campaign/stop/v1", "kink-campaign/stop/v2"] {
        let mut staged = identity.clone();
        staged["stop"] = retired.into();
        assert_eq!(identity_difference(&staged).as_deref(), Some("stop"));
    }
    // KINK-observation-traces T3b: the observation slot is a component, and an identity written
    // before it (every other component equal) differs at it. T7: v2 closes a channel by a cycle
    // where its path returns to an earlier state with nothing new observed, so one written under
    // v1 differs too. T8: v3 compares a run that splits by its channels' prefix sets where v2
    // opened every channel at the first branch, so one written under v2 differs as well.
    // v4 closes every channel of a mutant's run with no start by UNDEF at 0,
    // so one written under v3 differs too. v5 (R2-1) reads a settled return of a mutant's one
    // path as the empty set of ends in every state slot, and latches a difference outside a
    // test's stop set, so one written under v4 differs as well. v6 (Foldiboy round 3) judges a
    // mark on the facts known at its point and latches where a count passes the baseline's, so
    // one written under v5 differs too. v8 (R1-UNDEF-REVERT) closes an undefined step's path by
    // END, its pre-step configuration being final (t02 [ruling.kore] (3)), where v7 closed it by
    // UNDEF, so one written under v7 differs as well.
    assert_eq!(identity["observation"], kink_campaign::OBSERVATION_VERSION);
    assert_eq!(
        kink_campaign::OBSERVATION_VERSION,
        "kink-campaign/observation/v8"
    );
    let mut withdrawing = identity.clone();
    withdrawing["observation"] = json!("kink-campaign/observation/v5");
    assert_eq!(
        identity_difference(&withdrawing).as_deref(),
        Some("observation")
    );
    let mut cycle_unknown = identity.clone();
    cycle_unknown["observation"] = json!("kink-campaign/observation/v4");
    assert_eq!(
        identity_difference(&cycle_unknown).as_deref(),
        Some("observation")
    );
    let mut opened_at_no_start = identity.clone();
    opened_at_no_start["observation"] = json!("kink-campaign/observation/v3");
    assert_eq!(
        identity_difference(&opened_at_no_start).as_deref(),
        Some("observation")
    );
    let mut one_path = identity.clone();
    one_path["observation"] = json!("kink-campaign/observation/v2");
    assert_eq!(
        identity_difference(&one_path).as_deref(),
        Some("observation")
    );
    let mut before = identity.clone();
    before.as_object_mut().unwrap().remove("observation");
    assert_eq!(identity_difference(&before).as_deref(), Some("observation"));
    let mut acyclic = identity.clone();
    acyclic["observation"] = json!("kink-campaign/observation/v1");
    assert_eq!(
        identity_difference(&acyclic).as_deref(),
        Some("observation")
    );
    assert_eq!(identity_difference(&identity), None);
    // Re-pin L2-1: coverage v2 (equations, matched and applied) is another coverage reading, so
    // an identity written under v1 (f0fc3a1: every other component equal) differs at it, and
    // every store keyed on the identity misses or refuses it. Re-pin L2-1-tail: v3 (a rewrite
    // rule edit of its requires and right-hand side is witnessed by matched) differs from v2 as
    // well (72503de: every other component equal). v4 (every rewrite rule edit not confined to
    // its right-hand side or ensures is witnessed by matched) differs from v3 as well.
    assert_eq!(identity["coverage"], "kink/coverage/v4");
    for retired in ["kink/coverage/v1", "kink/coverage/v2", "kink/coverage/v3"] {
        let mut old = identity.clone();
        old["coverage"] = json!(retired);
        assert_eq!(identity_difference(&old).as_deref(), Some("coverage"));
    }
    for component in KINK_IDENTITY {
        let mut changed = identity.clone();
        changed[component.key] = json!(format!("{}-other", component.value));
        assert_eq!(
            identity_difference(&changed).as_deref(),
            Some(component.key)
        );
        let mut missing = identity.clone();
        missing.as_object_mut().unwrap().remove(component.key);
        assert_eq!(
            identity_difference(&missing).as_deref(),
            Some(component.key)
        );
    }
    let mut extra = identity.clone();
    extra["later_algorithm"] = json!("kink/later/v1");
    assert_eq!(
        identity_difference(&extra).as_deref(),
        Some("later_algorithm")
    );
    assert_eq!(identity_difference(&json!(null)).as_deref(), Some(""));
}
