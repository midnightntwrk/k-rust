//! Descriptor-bundle lowering into target-neutral semantic IR.

mod built_maps;
mod catalog;
mod cell_alternatives;
mod cell_states;
mod collection_methods;
mod collection_types;
mod composition;
mod configuration;
mod configuration_rules;
mod cons_lists;
mod constants;
mod definedness;
mod denotation;
mod equation_alternatives;
mod error;
mod evaluation;
mod family_precedence;
mod fresh;
mod function_patterns;
mod grammar;
pub(crate) mod group_records;
mod infer;
mod lexicals;
mod list_patterns;
mod lists;
mod local_functions;
mod map_literals;
pub(crate) use constants::CONSTANT_FRAME_LABEL;
pub(crate) use lists::value_list_overloads;
mod ml;
mod open_sorts;
mod operators;
mod or_positions;
mod origin;
mod overload;
mod package;
mod patterns;
mod prune;
mod raw_k;
mod record_updates;
pub(crate) use cell_states::variable_occurrences;
pub(crate) use record_updates::structured_rule_long_form;
mod binder_names;
mod elaborate;
mod references;
mod restriction;
mod result_sorts;
mod rules;
mod set_instances;
mod smt;
mod spec_modules;
mod statics;
mod subject_roots;
mod subjects;
pub(crate) mod token_collisions;
mod tokens;
mod total_values;
mod visibility;

pub use error::{
    DescriptorLoweringError, FreshProblem, ImplicitPresentCell, LexicalProblem, NondetGroupProblem,
    OperatorProblem,
};

use crate::overlap::OverlapViolation;
pub use definedness::guard_warnings;
pub use open_sorts::{OpenSortAnalysis, analyze_open_sorts};
pub use prune::PruningPolicy;
pub use raw_k::{RawKPolicy, raw_k_policy};
pub use total_values::assumed_warnings;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use krs_ir::{
    BuiltinSort, Descriptor, DescriptorBundle, DescriptorDeclaration, DescriptorIndex,
    DescriptorPayload, ModuleId, PackageId, ProvenanceRole, StableItemId,
};
use krs_ir_levels::{SemanticModule, SemanticTheory};

use catalog::{DeclarationCatalog, build_production_catalog, build_semantic_sort_parents};
use package::{lower_package_module, lower_spec_module};
use references::validate_all_stable_references;

/// The bundle's descriptors in identity order, each constant inlined at its uses: a constant is
/// a name for a term, so every use becomes the term before anything else reads the bundle, and
/// no later check sees a constant. The alternatives at an equation's subject root are moved
/// below the function it defines, which they apply alike, so no later check sees them there.
fn ordered_descriptors(
    bundle: &DescriptorBundle,
) -> Result<constants::Inlined<'_>, DescriptorLoweringError> {
    let mut descriptors = bundle.descriptors().iter().collect::<Vec<_>>();
    descriptors.sort_by(|left, right| left.id().cmp(right.id()));
    let mut inlined = constants::inline_constants(&descriptors)?;
    inlined.descriptors = equation_alternatives::distribute_root_alternatives(inlined.descriptors)?;
    inlined.descriptors = map_literals::read_map_literals(inlined.descriptors)?;
    Ok(inlined)
}

/// The modules `lowered` holds, unless a judgment of what a head resolves to (`resolution`: a
/// subject's root, a function in a pattern) refused a sentence. That judgment is about a term
/// whose names and sorts resolve, which the sentence's lowering and the evaluation steps' check
/// of its hole decide: a name that resolves to nothing, or a sort mistake, leaves no resolved
/// term to judge, so the reader fixes it first, and their author error about the same item is
/// told instead. Lowering stops at the first item that fails, so when another item failed
/// first, the refused item is judged on its own (`judge_alone`), which no other item's mistake
/// decides. Any other error of the refused item, internal (a check that assumes the judgment
/// held), is told after the judgment.
fn resolved_first(
    resolution: Result<(), DescriptorLoweringError>,
    lowered: Result<Vec<SemanticModule>, DescriptorLoweringError>,
    judge_alone: impl FnOnce(&StableItemId) -> Result<(), DescriptorLoweringError>,
) -> Result<Vec<SemanticModule>, DescriptorLoweringError> {
    let is_author = |error: &DescriptorLoweringError| {
        krs_diagnostic::ToDiagnostic::to_diagnostic(error)
            .code
            .kind()
            == krs_diagnostic::codes::CodeKind::Author
    };
    let resolution = match (resolution, lowered) {
        (Ok(()), lowered) => return lowered,
        (Err(resolution), Err(lowering))
            if lowering.subject_item().is_some()
                && lowering.subject_item() == resolution.subject_item() =>
        {
            return Err(if is_author(&lowering) {
                lowering
            } else {
                resolution
            });
        }
        (Err(resolution), Err(_)) => resolution,
        (Err(resolution), Ok(_)) => return Err(resolution),
    };
    match resolution.subject_item().map(judge_alone) {
        Some(Err(own)) if is_author(&own) => Err(own),
        _ => Err(resolution),
    }
}

/// The inference catalog's subsort judge over the bundle's descriptors, as lowering builds it.
///
/// # Errors
///
/// Returns the lowering error of a constant that does not inline.
#[cfg(feature = "test-support")]
pub(crate) fn catalog_subsort_judge(
    bundle: &DescriptorBundle,
) -> Result<
    impl Fn(&krs_ir_levels::SemanticSortRef, &krs_ir_levels::SemanticSortRef) -> bool + use<>,
    DescriptorLoweringError,
> {
    let inlined = ordered_descriptors(bundle)?;
    let descriptors = inlined
        .descriptors
        .iter()
        .map(AsRef::as_ref)
        .collect::<Vec<&Descriptor>>();
    let parents = build_semantic_sort_parents(&descriptors);
    Ok(
        move |candidate: &krs_ir_levels::SemanticSortRef,
              expected: &krs_ir_levels::SemanticSortRef| {
            catalog::semantic_is_subsort(candidate, expected, &parents)
        },
    )
}

/// Resolves one descriptor bundle into checked target-neutral IR.
///
/// This boundary performs no Cargo work and has no adapter knowledge. Named
/// paths are joined exclusively through their parser-owned
/// [`ProvenanceKey`](krs_ir::ProvenanceKey);
/// there is no short-name lookup or guessed constructor resolution.
///
/// # Errors
///
/// Returns [`DescriptorLoweringError`] for duplicate or dangling identities,
/// wrong descriptor shapes, parser/reference disagreement, malformed terms,
/// invalid generated identities, or a failed whole-theory invariant.
pub fn lower_descriptor_bundle(
    bundle: &DescriptorBundle,
) -> Result<SemanticTheory, DescriptorLoweringError> {
    lower_bundle(bundle, false, None, &PruningPolicy::default()).map(|retained| retained.theory)
}

/// [`lower_descriptor_bundle`] for a composed definition whose root package is `root`: the
/// bundle's packages are `root` and the selected packages of its dependency closure, so the
/// definition holds every one of them, `root`'s module importing each that the packages' own
/// references do not reach ([`composition`]). Unreachable non-syntax functions from non-root
/// dependency packages are pruned.
///
/// # Errors
///
/// As [`lower_descriptor_bundle`].
pub fn lower_composed_bundle(
    bundle: &DescriptorBundle,
    root: &PackageId,
) -> Result<SemanticTheory, DescriptorLoweringError> {
    lower_composed_bundle_with_pruning(bundle, root, &PruningPolicy::default())
}

/// [`lower_composed_bundle`] with an explicit [`PruningPolicy`] naming shared helper modules in
/// `root` and any extra functions explicitly kept in the reachability root set.
///
/// # Errors
///
/// As [`lower_composed_bundle`], or when a `policy.keep` entry matches no function or is
/// ambiguous.
pub fn lower_composed_bundle_with_pruning(
    bundle: &DescriptorBundle,
    root: &PackageId,
    policy: &PruningPolicy,
) -> Result<SemanticTheory, DescriptorLoweringError> {
    lower_bundle(bundle, false, Some(root), policy).map(|retained| retained.theory)
}

/// What lowering a descriptor bundle computes on the way to its semantic theory and keeps in
/// process for a caller that judges edits of the emitted K: the modules before the derivation
/// passes, from which a sentence is derived again, and what the rule-level admission checks
/// read.
#[derive(Clone, Debug)]
pub struct RetainedLowering {
    /// The modules after every rule-level check and the static rewriting, before
    /// `lift_local_functions` and the definedness tests: each sentence's pre-derivation form.
    pre_derivation: Vec<SemanticModule>,
    /// The modules the rule-level admission checks take (after resolution, before the smtlib
    /// symbol check), in their order.
    admitted: Vec<SemanticModule>,
    /// The descriptors lowering reads, in identity order, each constant inlined at its uses,
    /// from which the admission checks' declaration index is built.
    descriptors: Vec<Descriptor>,
    /// Each readable rule's `cells!` rule as `krs expand` prints it ([`printed_rules`]), or why
    /// the printed rules do not mean the lowered ones.
    printed_rules: Result<BTreeMap<StableItemId, Descriptor>, DescriptorLoweringError>,
    /// The subsort parents of every sort, as the admission checks read them.
    sort_parents:
        BTreeMap<krs_ir_levels::SemanticSortRef, BTreeSet<krs_ir_levels::SemanticSortRef>>,
    /// The checked theory [`lower_descriptor_bundle`] returns.
    theory: SemanticTheory,
}

impl RetainedLowering {
    /// The modules before the derivation passes, in theory order.
    #[must_use]
    pub fn pre_derivation(&self) -> &[SemanticModule] {
        &self.pre_derivation
    }

    /// The modules the rule-level admission checks take.
    #[must_use]
    pub fn admitted(&self) -> &[SemanticModule] {
        &self.admitted
    }

    /// The descriptors lowering reads, in identity order, constants inlined.
    #[must_use]
    pub fn descriptors(&self) -> &[Descriptor] {
        &self.descriptors
    }

    /// Each readable rule's `cells!` rule, by the rule's id, as `krs expand` prints it: the
    /// elaboration of the collected descriptor, whose constants are named as written.
    ///
    /// # Errors
    ///
    /// Returns the internal error of a printed rule that does not elaborate, or whose constants
    /// inlined do not give the lowered elaboration ([`printed_rules`]).
    pub fn printed_rules(
        &self,
    ) -> Result<&BTreeMap<StableItemId, Descriptor>, &DescriptorLoweringError> {
        self.printed_rules.as_ref()
    }

    /// The subsort parents the admission checks read.
    #[must_use]
    pub const fn sort_parents(
        &self,
    ) -> &BTreeMap<krs_ir_levels::SemanticSortRef, BTreeSet<krs_ir_levels::SemanticSortRef>> {
        &self.sort_parents
    }

    /// The checked semantic theory.
    #[must_use]
    pub const fn theory(&self) -> &SemanticTheory {
        &self.theory
    }

    /// The theory, consuming the rest.
    #[must_use]
    pub fn into_theory(self) -> SemanticTheory {
        self.theory
    }
}

/// [`lower_descriptor_bundle`], or [`lower_composed_bundle`] with the root package `root`,
/// keeping what it computes on the way ([`RetainedLowering`]).
///
/// # Errors
///
/// As [`lower_descriptor_bundle`].
pub fn lower_descriptor_bundle_retained(
    bundle: &DescriptorBundle,
    root: Option<&PackageId>,
) -> Result<RetainedLowering, DescriptorLoweringError> {
    lower_descriptor_bundle_retained_with_pruning(bundle, root, &PruningPolicy::default())
}

/// [`lower_descriptor_bundle_retained`] with an explicit [`PruningPolicy`].
///
/// # Errors
///
/// As [`lower_descriptor_bundle_retained`], or when a `policy.keep` entry matches no function or
/// is ambiguous.
pub fn lower_descriptor_bundle_retained_with_pruning(
    bundle: &DescriptorBundle,
    root: Option<&PackageId>,
    policy: &PruningPolicy,
) -> Result<RetainedLowering, DescriptorLoweringError> {
    lower_bundle(bundle, true, root, policy)
}

/// Lowers `bundle`, composed with the root package `root` when it is given; with `retain`, keeps
/// what [`RetainedLowering`] holds beside the theory, which is otherwise left empty.
#[expect(
    clippy::too_many_lines,
    reason = "Lowering keeps the whole-bundle checks in their fixed order."
)]
fn lower_bundle(
    bundle: &DescriptorBundle,
    retain: bool,
    root: Option<&PackageId>,
    policy: &PruningPolicy,
) -> Result<RetainedLowering, DescriptorLoweringError> {
    let inlined = ordered_descriptors(bundle)?;
    let descriptors = inlined
        .descriptors
        .iter()
        .map(AsRef::as_ref)
        .collect::<Vec<&Descriptor>>();
    let configurations = descriptors
        .iter()
        .filter(|descriptor| {
            matches!(
                descriptor.payload(),
                DescriptorPayload::FixedConfiguration(_)
            )
        })
        .collect::<Vec<_>>();
    if configurations.len() != 1 {
        // A second configuration is the one to remove or merge; none has nothing to point at.
        let range = |index: usize| {
            configurations
                .get(index)
                .and_then(|descriptor| self::origin::item_range(descriptor))
                .map(Box::new)
        };
        return Err(DescriptorLoweringError::ConfigurationCount {
            names: configurations
                .iter()
                .map(|descriptor| descriptor.id().item_name().to_owned())
                .collect(),
            groups: if configurations.is_empty() {
                descriptors
                    .iter()
                    .filter(|descriptor| matches!(descriptor.payload(), DescriptorPayload::Cell(_)))
                    .map(|descriptor| descriptor.id().item_name().to_owned())
                    .collect()
            } else {
                Vec::new()
            },
            range: range(1),
            first: range(0),
            item: configurations
                .get(1)
                .map(|descriptor| Box::new(descriptor.id().clone())),
        });
    }

    let declarations = DescriptorIndex::from_descriptors(descriptors.iter().copied());
    validate_all_stable_references(&descriptors, &declarations)?;
    let semantic_sort_parents = build_semantic_sort_parents(&descriptors);
    let production_catalog = build_production_catalog(&descriptors)?;
    cons_lists::check_cons_lists(&descriptors, &production_catalog)?;
    collection_types::check_production_types(&descriptors, &production_catalog)?;
    constants::check_constants(
        &inlined.constants,
        &declarations,
        &production_catalog,
        &semantic_sort_parents,
    )?;
    // A readable rule means its elaborated `cells!` rule: from here on each is read in that one
    // form, and one that does not elaborate keeps its refusal for its sentence's lowering.
    let readable = elaborate::elaborate_readable_rules(
        &descriptors,
        &declarations,
        &semantic_sort_parents,
        &production_catalog,
    );
    let printed_rules = if retain {
        printed_rules(bundle, &readable, &declarations, &production_catalog)
    } else {
        Ok(BTreeMap::new())
    };
    let descriptors = descriptors
        .iter()
        .map(|descriptor| readable.descriptor(descriptor))
        .collect::<Vec<&Descriptor>>();
    let declarations = DescriptorIndex::from_descriptors(descriptors.iter().copied());
    let retained_descriptors = if retain {
        descriptors
            .iter()
            .map(|descriptor| (*descriptor).clone())
            .collect()
    } else {
        Vec::new()
    };
    // What a head resolves to decides these, about terms whose names and sorts the sentence's
    // lowering resolves: a sentence's name or sort mistake is told before them
    // ([`resolved_first`]).
    let resolution = subject_roots::check_subject_roots(&descriptors, &production_catalog)
        .and_then(|()| {
            function_patterns::check_function_patterns(
                &descriptors,
                &production_catalog,
                &declarations,
                &semantic_sort_parents,
            )
        });
    let mut declaration_metadata = bundle
        .declarations()
        .iter()
        .cloned()
        .map(|declaration| (declaration.id().clone(), declaration))
        .collect::<BTreeMap<_, _>>();
    for descriptor in &descriptors {
        declaration_metadata
            .entry(descriptor.id().clone())
            .or_insert_with(|| {
                DescriptorDeclaration::new(
                    descriptor.id().clone(),
                    krs_ir::RustVisibility::Inherited,
                    None,
                )
            });
    }

    validate_builtin_sort_names(&descriptors, &declaration_metadata)?;

    let mut packages = BTreeMap::<PackageId, Vec<&Descriptor>>::new();
    for descriptor in descriptors {
        packages
            .entry(descriptor.id().package().clone())
            .or_default()
            .push(descriptor);
    }
    let module_ids = packages
        .keys()
        .map(|package| Ok((package.clone(), ModuleId::new(package.k_namespace())?)))
        .collect::<Result<BTreeMap<_, _>, DescriptorLoweringError>>()?;
    let pattern_packages = patterns::pattern_packages(&packages, &inlined.constants)?;
    let declaration_catalog = DeclarationCatalog {
        descriptors: &declarations,
        metadata: &declaration_metadata,
        readable: &readable,
    };
    let lowered = (|| {
        let mut modules = Vec::with_capacity(packages.len());
        let mut package_specs = Vec::new();
        for (package, package_descriptors) in packages {
            let split = spec_modules::split_package(&package, &package_descriptors)?;
            modules.push(
                lower_package_module(
                    &package,
                    &split.definition,
                    &package_descriptors,
                    &module_ids,
                    &declaration_catalog,
                    &semantic_sort_parents,
                    &production_catalog,
                )?
                .with_int_literals(bundle.int_literals(&package)),
            );
            if !split.specs.is_empty() {
                package_specs.push((package, split.specs));
            }
        }
        patterns::check_outside_closure(&pattern_packages, root, &module_ids, &modules)?;
        crate::ends::import_configuration(&mut modules);
        if let Some(root) = root.and_then(|root| module_ids.get(root)) {
            composition::import_composition(&mut modules, root);
        }
        // Only the main package's spec modules belong to this build (KF-041).
        if let Some(main) =
            crate::lowering::main_semantic_module(&modules).map(|module| module.id().clone())
            && let Some((package, specs)) = package_specs
                .into_iter()
                .find(|(package, _)| module_ids.get(package) == Some(&main))
        {
            let mut reserved = BTreeSet::new();
            for module in &modules {
                reserved.insert(module.id().as_str().to_owned());
                reserved.insert(format!("{}-SYNTAX", module.id().as_str()));
            }
            reserved.insert(format!("{}-SPEC", main.as_str()));
            let (declarations, members): (Vec<_>, Vec<_>) = specs.into_iter().unzip();
            let imports = spec_modules::resolve_imports(
                &package,
                &declarations,
                &module_ids,
                &|package: &PackageId| bundle.crate_name(package),
                &main,
                &reserved,
            )?;
            for ((spec, descriptors), imports) in declarations.iter().zip(&members).zip(imports) {
                modules.push(lower_spec_module(
                    spec,
                    imports,
                    descriptors,
                    &declaration_catalog,
                    &semantic_sort_parents,
                    &production_catalog,
                )?);
            }
        }
        Ok(modules)
    })();
    // A context's or a heat or cool rule's hole is a name its pattern binds, which the
    // whole-theory check of evaluation steps judges: a name mistake as well.
    let lowered = lowered.and_then(|mut modules| {
        evaluation::import_default_result(&mut modules);
        if !uses_framework(&modules) {
            modules.retain(|module| !crate::partition::is_framework_module(module.id()));
        }
        modules.sort_by(|left, right| left.id().cmp(right.id()));
        overload::check_overloads(&modules, &semantic_sort_parents)?;
        family_precedence::check_chainless_families(&modules, &semantic_sort_parents)?;
        tokens::check_token_sorts(&modules)?;
        tokens::check_program_token_fields(&modules)?;
        token_collisions::check_token_collisions(&modules)?;
        lexicals::check_lexicals(&modules)?;
        lists::check_syntax_lists(&modules, &semantic_sort_parents)?;
        fresh::check_fresh_generators(&modules)?;
        evaluation::check_evaluation_steps(&modules)?;
        Ok(modules)
    });
    let modules = resolved_first(resolution, lowered, |item| {
        declarations.get(item).map_or(Ok(()), |descriptor| {
            package::judge_alone(
                descriptor,
                &declaration_catalog,
                &semantic_sort_parents,
                &production_catalog,
            )
        })
    })?;
    let modules = if let Some(root) = root {
        prune::prune_unreachable_library_functions(modules, root, policy, bundle)?
    } else {
        modules
    };
    let admitted = if retain { modules.clone() } else { Vec::new() };
    // A binder's name is judged against what the author declared and how the author wrote the
    // sentence: the bundle's own descriptors, before constants are inlined and readable rules
    // elaborated.
    binder_names::check_binder_names(&modules, &DescriptorIndex::new(bundle))?;
    let modules = admit_rules(modules, &declarations, &semantic_sort_parents)?;
    let pre_derivation = if retain { modules.clone() } else { Vec::new() };
    let modules = local_functions::lift_local_functions(modules)?;
    let modules = definedness::guard_conditions(modules)?;
    total_values::check_total_values(&modules)?;
    // A package's items are named by its library's crate name, which the bundle records where
    // it is not the package's default.
    let theory = checked_theory(modules)?
        .with_crate_names(bundle.crate_names())
        .map_err(|error| {
            DescriptorLoweringError::unsupported_shape("package crate names", error.to_string())
        })?;
    Ok(RetainedLowering {
        pre_derivation,
        admitted,
        descriptors: retained_descriptors,
        printed_rules,
        sort_parents: if retain {
            semantic_sort_parents
        } else {
            BTreeMap::new()
        },
        theory,
    })
}

/// Each readable rule of `bundle` as `krs expand` prints it: the collected descriptor, its
/// constants named as the author wrote them, elaborated with its binders at the sorts of its
/// lowered elaboration in `readable` ([`elaborate::printed_readable_rules`]).
///
/// A constant is a name for its value, so the printed rule means the lowered one exactly when
/// inlining its constants gives the lowered elaboration, node keys included: the printer reads
/// lowering's choices (an operator's operation, a list level's constructor) by those keys. That
/// is checked here for every printed rule, up to what the two orders of inlining and elaborating
/// spell apart and the printer does not read ([`comparable`]).
///
/// # Errors
///
/// Returns an internal error naming the first rule whose inlined print is not its lowered
/// elaboration, or the error of a rule that does not elaborate again or inline.
fn printed_rules(
    bundle: &DescriptorBundle,
    readable: &elaborate::ReadableRules,
    declarations: &DescriptorIndex<'_>,
    catalog: &BTreeMap<StableItemId, catalog::ProductionSignature>,
) -> Result<BTreeMap<StableItemId, Descriptor>, DescriptorLoweringError> {
    let mut collected = bundle.descriptors().iter().collect::<Vec<_>>();
    collected.sort_by(|left, right| left.id().cmp(right.id()));
    // A map literal reads as lowering reads it, before it is elaborated.
    let read = map_literals::read_map_literals(
        collected
            .iter()
            .map(|descriptor| Cow::Borrowed(*descriptor))
            .collect(),
    )?;
    let collected = read.iter().map(AsRef::as_ref).collect::<Vec<_>>();
    let printed = elaborate::printed_readable_rules(&collected, readable, declarations, catalog)?;
    let replaced = collected
        .iter()
        .map(|descriptor| printed.get(descriptor.id()).unwrap_or(descriptor))
        .collect::<Vec<_>>();
    let inlined = constants::inline_constants(&replaced)?;
    for descriptor in &inlined.descriptors {
        if !printed.contains_key(descriptor.id()) {
            continue;
        }
        let agrees = match readable.elaborated(descriptor.id()) {
            Some(lowered) => {
                lowered == descriptor.as_ref() || comparable(lowered)? == comparable(descriptor)?
            }
            None => false,
        };
        if !agrees {
            return Err(DescriptorLoweringError::unsupported_shape(
                "printed readable rule",
                format!(
                    "the printed rule {} with its constants inlined is not the rule lowered",
                    descriptor.id()
                ),
            ));
        }
    }
    Ok(printed)
}

/// An elaborated rule `descriptor` as [`printed_rules`] compares it, as JSON: what the two orders
/// of inlining and elaborating may spell apart, and the printer does not read, is made one.
///
/// - Each key of a node a constant's inlining gives ([`krs_ir::ProvenanceRole::InlinedConstant`])
///   is numbered by its first occurrence in the payload, and the node origins are in key order.
///   Inlining numbers those nodes in the order it visits the payload, which differs between a
///   readable rule and its elaboration; the numbering names no node the author wrote, and the
///   printed rule, whose constants are not inlined, holds none of those keys.
/// - A K-sequence item's own key is its term's key. The elaboration keys an item by its term,
///   which inlining replaces after the elaboration in one order and before it in the other; the
///   printer reads the term, never the item's key.
fn comparable(descriptor: &Descriptor) -> Result<serde_json::Value, DescriptorLoweringError> {
    fn renumber(
        value: &mut serde_json::Value,
        role: &serde_json::Value,
        numbering: &mut BTreeMap<u64, u64>,
    ) {
        match value {
            serde_json::Value::Object(object) => {
                if object.len() == 2 && object.get("role") == Some(role) {
                    if let Some(ordinal) = object.get("ordinal").and_then(serde_json::Value::as_u64)
                    {
                        let next = u64::try_from(numbering.len()).unwrap_or(u64::MAX);
                        let renumbered = *numbering.entry(ordinal).or_insert(next);
                        object.insert("ordinal".to_owned(), renumbered.into());
                    }
                    return;
                }
                for value in object.values_mut() {
                    renumber(value, role, numbering);
                }
            }
            serde_json::Value::Array(values) => {
                for value in values {
                    renumber(value, role, numbering);
                }
            }
            _ => {}
        }
    }
    let unserializable = |error: serde_json::Error| {
        DescriptorLoweringError::unsupported_shape("printed readable rule", error.to_string())
    };
    let role =
        serde_json::to_value(krs_ir::ProvenanceRole::InlinedConstant).map_err(unserializable)?;
    let mut payload = descriptor.payload().clone();
    if let DescriptorPayload::ConfigurationRule(rule) = &mut payload {
        items_keyed_by_their_terms(rule);
    }
    let mut value = serde_json::json!({
        "id": serde_json::to_value(descriptor.id()).map_err(unserializable)?,
        "payload": serde_json::to_value(payload).map_err(unserializable)?,
        "provenance": serde_json::to_value(descriptor.provenance()).map_err(unserializable)?,
    });
    let mut numbering = BTreeMap::new();
    for part in ["payload", "provenance"] {
        if let Some(part) = value.get_mut(part) {
            renumber(part, &role, &mut numbering);
        }
    }
    if let Some(serde_json::Value::Array(origins)) = value
        .get_mut("provenance")
        .and_then(|provenance| provenance.get_mut("origins"))
    {
        origins.sort_by_cached_key(|origin| origin.get("key").map(ToString::to_string));
    }
    Ok(value)
}

/// `rule` with each K-sequence item keyed by its term ([`comparable`]).
fn items_keyed_by_their_terms(rule: &mut krs_ir::DescriptorConfigurationRule) {
    fn state(value: &mut krs_ir::ProtocolRuleStateTerm<krs_ir::DescriptorTerm>) {
        match value {
            krs_ir::ProtocolRuleStateTerm::KSequence(sequence) => {
                for item in &mut sequence.items {
                    item.key = collection_types::term_key(&item.value).clone();
                }
            }
            krs_ir::ProtocolRuleStateTerm::Present { value } => state(value),
            krs_ir::ProtocolRuleStateTerm::Record(record) => {
                for field in &mut record.fields {
                    state(&mut field.value);
                }
            }
            krs_ir::ProtocolRuleStateTerm::Instances(instances) => {
                for instance in instances.front.iter_mut().chain(&mut instances.back) {
                    for field in &mut instance.fields {
                        state(&mut field.value);
                    }
                }
            }
            krs_ir::ProtocolRuleStateTerm::Term(_)
            | krs_ir::ProtocolRuleStateTerm::Group(_)
            | krs_ir::ProtocolRuleStateTerm::Map(_)
            | krs_ir::ProtocolRuleStateTerm::Absent => {}
        }
    }
    let cells = rule
        .subject
        .cells
        .iter_mut()
        .chain(rule.result.iter_mut().flat_map(|result| &mut result.cells));
    for cell in cells {
        state(&mut cell.value);
    }
}

/// The rule-level admission checks and the static rewriting that [`lower_descriptor_bundle`]
/// applies to the lowered modules after resolution, in its order (the smtlib symbols through the
/// overlap checks of transitions, equations and match arms): the modules the derivation passes
/// take, or the first refusal.
///
/// `declarations` indexes the descriptors the modules are lowered from and `sort_parents` gives
/// every sort's subsort parents, as lowering computes them.
///
/// # Errors
///
/// The first rule-level refusal, as `lower_descriptor_bundle` reports it.
#[expect(
    clippy::too_many_lines,
    reason = "The rule-level checks stay in lowering's fixed order, each error mapped where it is found."
)]
pub(crate) fn admit_rules(
    modules: Vec<SemanticModule>,
    declarations: &DescriptorIndex<'_>,
    sort_parents: &BTreeMap<
        krs_ir_levels::SemanticSortRef,
        BTreeSet<krs_ir_levels::SemanticSortRef>,
    >,
) -> Result<Vec<SemanticModule>, DescriptorLoweringError> {
    smt::check_smtlib_symbols(&modules)?;
    restriction::check_equation_restrictions(&modules)?;
    or_positions::check_or_pattern_positions(&modules)?;
    list_patterns::check_list_patterns(&modules)?;
    restriction::check_smt_lemmas(&modules)?;
    result_sorts::check_result_sorts(&modules)?;
    let modules = statics::static_clauses(modules, sort_parents)?;
    visibility::check_proof_visibility(&modules)?;
    spec_modules::check_spec_lemmas(&modules)?;
    spec_modules::check_spec_identifiers(&modules)?;
    subjects::check_instance_contexts(&modules, declarations)?;
    crate::ends::check_ends(&modules)?;
    if let Some(violation) = crate::overlap::first_overlap_violation(&modules) {
        let range = |rule: &StableItemId| {
            declarations
                .get(rule)
                .and_then(exact_rule_head_range)
                .map(Box::new)
        };
        return Err(match violation {
            OverlapViolation::Overlap { first, second } => {
                DescriptorLoweringError::OverlappingRules {
                    second_head_range: range(&second),
                    first: Box::new(first),
                    second: Box::new(second),
                }
            }
            OverlapViolation::SingleMemberGroup { group, rule } => {
                DescriptorLoweringError::NondetGroup {
                    range: range(&rule),
                    rule: Box::new(rule),
                    problem: NondetGroupProblem::SingleMember { group },
                }
            }
            OverlapViolation::MixedPriorityGroup {
                group,
                rule,
                priorities,
            } => DescriptorLoweringError::NondetGroup {
                range: range(&rule),
                rule: Box::new(rule),
                problem: NondetGroupProblem::MixedPriorities { group, priorities },
            },
            OverlapViolation::AmbiguousAlternatives {
                rule,
                first,
                second,
                range,
            } => DescriptorLoweringError::AmbiguousOrPattern {
                rule: Box::new(rule),
                first,
                second,
                range: range.map(Box::new),
            },
            OverlapViolation::StaleGroupMember { group, rule } => {
                DescriptorLoweringError::NondetGroup {
                    range: range(&rule),
                    rule: Box::new(rule),
                    problem: NondetGroupProblem::StaleMember { group },
                }
            }
        });
    }
    // In krs-compiler's own test builds, the guard families' reading of
    // equation pairs is checked to contain every pair the equation check finds
    // may both apply. Other crates' tests check it explicitly through
    // `testing::equation_pairs_outside_guard_family_unifications`.
    #[cfg(test)]
    {
        let (_, missing) = crate::guard_families::equation_pairs_outside_unifications(&modules);
        assert!(
            missing.is_empty(),
            "equation pairs the overlap check of equations compares have no guard-family unification: {missing:#?}"
        );
    }
    if let Some(overlap) = crate::equation_domain::first_equation_overlap(&modules) {
        if let Some(arms) = declarations
            .get(&overlap.first)
            .zip(declarations.get(&overlap.second))
            .and_then(|(first, second)| branch_ranges(first, second))
        {
            return Err(DescriptorLoweringError::OverlappingMatchArms {
                function: overlap.function,
                first: Box::new(overlap.first),
                second: Box::new(overlap.second),
                application: overlap.application,
                results: Box::new(overlap.results),
                arms: Box::new(arms),
            });
        }
        let range = declarations
            .get(&overlap.second)
            .and_then(exact_rule_head_range)
            .map(Box::new);
        return Err(DescriptorLoweringError::OverlappingEquations {
            function: overlap.function,
            first: Box::new(overlap.first),
            second: Box::new(overlap.second),
            application: overlap.application,
            results: Box::new(overlap.results),
            second_head_range: range,
        });
    }
    if let Some(choice) = crate::equation_domain::first_equation_choice(&modules) {
        let range = choice.range.or_else(|| {
            declarations
                .get(&choice.equation)
                .and_then(exact_rule_head_range)
        });
        return Err(DescriptorLoweringError::OverlappingEquationChoices {
            function: choice.function,
            equation: Box::new(choice.equation),
            application: choice.application,
            choices: Box::new(choice.choices),
            results: Box::new(choice.results),
            range: range.map(Box::new),
        });
    }
    Ok(modules)
}

/// The checks [`lower_descriptor_bundle`] makes of each rule sentence alone before resolution
/// (a fresh binder's generator, a heat or cool rule's hole), then [`admit_rules`]: every check of
/// lowering that reads a rule sentence of the lowered modules, in lowering's order. The other
/// checks before resolution read only declarations and descriptors.
///
/// # Errors
///
/// The first refusal, as `lower_descriptor_bundle` reports it.
pub(crate) fn admit_sentences(
    modules: Vec<SemanticModule>,
    declarations: &DescriptorIndex<'_>,
    sort_parents: &BTreeMap<
        krs_ir_levels::SemanticSortRef,
        BTreeSet<krs_ir_levels::SemanticSortRef>,
    >,
) -> Result<Vec<SemanticModule>, DescriptorLoweringError> {
    fresh::check_fresh_generators(&modules)?;
    evaluation::check_evaluation_steps(&modules)?;
    admit_rules(modules, declarations, sort_parents)
}

/// The theory of `modules`, after the semantic theory's validation.
///
/// # Errors
///
/// A validator failure, located at the innermost term the validator was checking and naming the
/// item whose sentence it was checking.
pub(crate) fn checked_theory(
    modules: Vec<SemanticModule>,
) -> Result<SemanticTheory, DescriptorLoweringError> {
    SemanticTheory::new_located(modules).map_err(|failure| {
        let krs_ir_levels::SemanticFailure { error, item, at } = *failure;
        DescriptorLoweringError::InvalidSemanticTheory {
            error,
            range: at
                .and_then(|origin| origin.origin().exact_authored_range())
                .map(Box::new),
            item: item.map(Box::new),
        }
    })
}

/// One sentence derived as [`lower_descriptor_bundle`] derives it ([`derive_rule`]).
#[derive(Clone, Debug)]
pub(crate) struct DerivedRule {
    /// The derived sentence.
    pub(crate) rule: krs_ir_levels::SemanticRule,
    /// The productions of the functions `lift_local_functions` lifts out of the sentence, which
    /// its module declares beside it.
    pub(crate) productions: Vec<krs_ir_levels::SemanticProduction>,
    /// Their equations, derived too.
    pub(crate) equations: Vec<krs_ir_levels::SemanticRule>,
}

/// The sentence `rule` of the pre-derivation module `module`, derived as
/// [`lower_descriptor_bundle`] derives every sentence: `lift_local_functions`, which lifts each
/// sentence alone, then the definedness tests over `sorts` of the sentence and of each lifted
/// function's equations.
///
/// # Errors
///
/// The refusal of `lift_local_functions` or of the definedness pass.
pub(crate) fn derive_rule(
    module: &SemanticModule,
    rule: &krs_ir_levels::SemanticRule,
    sorts: &krs_ir_levels::definedness::Sorts,
) -> Result<DerivedRule, DescriptorLoweringError> {
    let lifted = local_functions::lift_in_rule(module, rule)?;
    let guard = |rule: krs_ir_levels::SemanticRule| definedness::guard_rule(&rule, sorts);
    Ok(DerivedRule {
        rule: guard(lifted.rule)?,
        productions: lifted.productions,
        equations: lifted
            .equations
            .into_iter()
            .map(guard)
            .collect::<Result<_, _>>()?,
    })
}

/// The exact authored range of a descriptor's first anchor of `role`.
/// Whether the definition uses the framework sorts, so that its K keeps the
/// framework module: some module imports it, which a module does exactly when
/// one of its declarations or rule sentences names `KItem` or `KResult` (as
/// with any package; a rule variable at `KItem` names it, whether its sort was
/// written or inferred), some sentence still refers to one of them without
/// an import recording it, or some sentence reads a collection KRS projects
/// (`m[k]`, `l[i]` at a sort `S`). Such a read is K's read, whose value is a
/// `KItem`, projected to `S`: the sentence uses `KItem` whether or not its
/// author named it, and the test that the read has a value reads it at
/// `KItem` (`definedness::guard_conditions`). Every definition has the
/// framework sorts; only what it uses is emitted.
fn uses_framework(modules: &[SemanticModule]) -> bool {
    modules
        .iter()
        .filter(|module| !crate::partition::is_framework_module(module.id()))
        .any(|module| {
            module
                .imports()
                .iter()
                .any(crate::partition::is_framework_module)
                || module.sentences().any(reads_projected_collection)
                || serde_json::to_value(module).is_ok_and(|module| names_framework_item(&module))
        })
}

/// Whether some term of `rule` reads a collection KRS projects to the sort its use expects.
pub(crate) fn reads_projected_collection(rule: &krs_ir_levels::SemanticRule) -> bool {
    fn holds_read(term: &krs_ir_levels::SemanticTerm) -> bool {
        let projected = match term.kind() {
            krs_ir_levels::IrTermKind::Map(operands) => operands.operation().spec().is_projected(),
            krs_ir_levels::IrTermKind::List(operands) => operands.operation().spec().is_projected(),
            krs_ir_levels::IrTermKind::Set(operands) => operands.operation().spec().is_projected(),
            _ => false,
        };
        projected || term.children().into_iter().any(holds_read)
    }
    rule.try_map_terms(&mut |term| {
        if holds_read(term) {
            Err(())
        } else {
            Ok(term.clone())
        }
    })
    .is_err()
}

/// Whether a serialized IR value names an item of the framework package
/// outside provenance: an item identity serializes with its `package`, whose
/// `k_namespace` is the framework's.
pub(crate) fn names_framework_item(value: &serde_json::Value) -> bool {
    match value {
        serde_json::Value::Object(fields) => fields.iter().any(|(key, field)| {
            key != "origin"
                && ((key == "package"
                    && field.get("k_namespace").and_then(serde_json::Value::as_str)
                        == Some(crate::partition::FRAMEWORK_NAMESPACE))
                    || names_framework_item(field))
        }),
        serde_json::Value::Array(items) => items.iter().any(names_framework_item),
        serde_json::Value::Null
        | serde_json::Value::Bool(_)
        | serde_json::Value::Number(_)
        | serde_json::Value::String(_) => false,
    }
}

fn exact_role_range(descriptor: &Descriptor, role: ProvenanceRole) -> Option<krs_ir::SourceRange> {
    descriptor
        .provenance()
        .origins()
        .iter()
        .find(|node| node.key.role() == role && node.key.ordinal() == 0)?
        .origin
        .exact_authored_range()
}

/// The authored branches of two equations that one function shorthand's
/// branching body defines: both name the function at one authored head, the
/// fn's name, which is not where their sort is written (an equation table's
/// rows name their function at the header, which is also their sort), and
/// each is named at its own branch rather than at the head.
fn branch_ranges(
    first: &Descriptor,
    second: &Descriptor,
) -> Option<(krs_ir::SourceRange, krs_ir::SourceRange)> {
    let head = exact_role_range(first, ProvenanceRole::RuleLeftApplicationHead)?;
    if exact_role_range(second, ProvenanceRole::RuleLeftApplicationHead)? != head
        || exact_role_range(first, ProvenanceRole::RuleType)? == head
    {
        return None;
    }
    let first_branch = exact_role_range(first, ProvenanceRole::RuleDeclaration)?;
    let second_branch = exact_role_range(second, ProvenanceRole::RuleDeclaration)?;
    (first_branch != head && second_branch != head).then_some((first_branch, second_branch))
}

/// The semantic sort a descriptor sort names.
pub(crate) fn semantic_sort(sort: &krs_ir::DescriptorSortRef) -> krs_ir_levels::SemanticSortRef {
    catalog::semantic_sort_ref(sort)
}

/// The source-map key semantic lowering gives the application whose head has
/// provenance `key` in `descriptor`, whatever operation it applies.
pub(crate) fn application_source_key(
    descriptor: &Descriptor,
    key: &krs_ir::ProvenanceKey,
) -> Option<krs_ir::SourceMapKey> {
    origin::semantic_origin(descriptor, key.clone(), "term-application")
        .ok()
        .map(|origin| origin.key().clone())
}

/// The source-map key of the term semantic lowering labels `label` at the
/// node with provenance `key`, as [`application_source_key`] gives an
/// application's.
pub(crate) fn semantic_source_key(
    descriptor: &Descriptor,
    key: &krs_ir::ProvenanceKey,
    label: &str,
) -> Option<krs_ir::SourceMapKey> {
    origin::semantic_origin(descriptor, key.clone(), label)
        .ok()
        .map(|origin| origin.key().clone())
}

/// The source-map key of the builtin List operation lowered at the
/// application with provenance `key`, as [`application_source_key`] gives a
/// constructor's: `[]` at a builtin `List` position lowers to `.List`.
pub(crate) fn list_operation_source_key(
    descriptor: &Descriptor,
    key: &krs_ir::ProvenanceKey,
) -> Option<krs_ir::SourceMapKey> {
    origin::semantic_origin(descriptor, key.clone(), "term-list-operation")
        .ok()
        .map(|origin| origin.key().clone())
}

/// The source-map key of the `list::item` that the bracket level with
/// provenance `key` lowered to at a builtin `List` position, as
/// [`application_source_key`] gives a constructor's.
pub(crate) fn list_notation_source_key(
    descriptor: &Descriptor,
    key: &krs_ir::ProvenanceKey,
) -> Option<krs_ir::SourceMapKey> {
    origin::semantic_origin(descriptor, key.clone(), "list-notation-item")
        .ok()
        .map(|origin| origin.key().clone())
}

/// The authored range of a rule's subject head, or of its name when the
/// subject has no application head (a `cells!` rule).
fn exact_rule_head_range(descriptor: &Descriptor) -> Option<krs_ir::SourceRange> {
    let origins = descriptor.provenance().origins();
    [
        ProvenanceRole::RuleLeftApplicationHead,
        ProvenanceRole::RuleDeclaration,
    ]
    .into_iter()
    .find_map(|role| {
        origins
            .iter()
            .find(|node| node.key.role() == role && node.key.ordinal() == 0)?
            .origin
            .exact_authored_range()
    })
}

fn validate_builtin_sort_names(
    descriptors: &[&Descriptor],
    metadata: &BTreeMap<StableItemId, DescriptorDeclaration>,
) -> Result<(), DescriptorLoweringError> {
    for descriptor in descriptors {
        if !matches!(descriptor.payload(), DescriptorPayload::Sort(_)) {
            continue;
        }
        let declaration = &metadata[descriptor.id()];
        let name = declaration.explicit_symbol.as_ref().map_or_else(
            || descriptor.id().item_name(),
            krs_ir::ExplicitSymbol::final_component,
        );
        if let Some(builtin) = BuiltinSort::ALL
            .into_iter()
            .find(|builtin| builtin.k_name() == name)
        {
            return Err(DescriptorLoweringError::BuiltinSortNameCollision {
                id: Box::new(descriptor.id().clone()),
                builtin,
                range: self::origin::item_range(descriptor).map(Box::new),
            });
        }
    }
    Ok(())
}
