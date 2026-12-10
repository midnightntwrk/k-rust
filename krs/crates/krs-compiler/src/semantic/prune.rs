//! Reachability pruning of unused library and shared helper-module functions.
//!
//! When an executable KRS definition imports a shared library crate (or shares sibling helper
//! modules across facets in the same crate via `helper-modules = [...]`), only a subset of the
//! library's `#[k::function]` declarations may be reachable from the executable definition.
//! Leaving unreachable library functions in the emitted `definition.k` bloats kompile,
//! internalization, per-mutant `DataFacts` critical-pair checks, `whole_text`, and Tier-1/Tier-2
//! coverage obligations—and can even poison the stage with `baseline-findings` from an uncalled
//! library function.
//!
//! This pass runs on the resolved `SemanticModule` list right before `admit_rules`, preserving:
//! - Every item of the root package outside `policy.helper_modules` (so forgotten local helpers
//!   in the definition's own modules are never silently erased).
//! - Every production asserted `program`, program syntax or not (the partition warns where the
//!   assertion cannot hold).
//! - Every non-function item everywhere (sorts, subsorts, constructors, program syntax, macros,
//!   rewrite rules, `anywhere` rules, declared ends, overloads, precedence/associativity groups).
//! - Every function reachable from root claims/spec modules, configuration initializers,
//!   `#[k::config_var(default = ...)]` defaults, context aliases, rewrite/alias/desugar/context
//!   rules, `anywhere` rules, `k::patterns!` parts, declared ends, and explicit `policy.keep`
//!   entries.
//! - Fails closed (prunes nothing) if any module contains `k::raw_k!` sentences.

use std::collections::{BTreeMap, BTreeSet};

use krs_ir::{
    ApplicationRef, DescriptorBundle, FixedInitializerContent, PackageId, ProductionAttribute,
    ProductionGroupId, SentenceKind, StableItemId, crate_name_in,
};
use krs_ir_levels::{
    IrMlKind, IrTermKind, RuleBodyRef, SemanticModule, SemanticProduction, SemanticRule,
    SemanticSortRef, SemanticTerm,
};

use super::error::DescriptorLoweringError;
use crate::instance_keys::InstanceKeys;
use crate::partition::is_program_syntax;

/// Policy controlling which library/helper functions may be pruned when lowering a composed
/// definition.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PruningPolicy {
    /// Root-crate Rust module paths (e.g. `["reference"]`) whose non-syntax functions are treated
    /// as shared helper-library surface eligible for reachability pruning alongside non-root
    /// dependency packages.
    pub helper_modules: BTreeSet<Vec<String>>,
    /// Function paths explicitly seeded into the reachability root set (for example, functions
    /// called only from `$call` typed inputs or in-definition `FLOW.toml` views/invariants).
    pub keep: BTreeSet<String>,
}

/// Prunes unreachable `internal`/non-syntax functions (and their attached equations / `#Ceil`
/// lemmas) from non-root dependency packages and root `policy.helper_modules`.
///
/// # Errors
///
/// Returns [`DescriptorLoweringError`] if an entry in `policy.keep` matches no function or is
/// ambiguous across multiple functions.
pub(super) fn prune_unreachable_library_functions(
    modules: Vec<SemanticModule>,
    root: &PackageId,
    policy: &PruningPolicy,
    bundle: &DescriptorBundle,
) -> Result<Vec<SemanticModule>, DescriptorLoweringError> {
    let kept_roots = resolve_keep_roots(&modules, root, &policy.keep, bundle)?;

    // Opaque `raw_k!` text may mention any declared function symbol; fail closed after validating
    // `keep` entries.
    if modules
        .iter()
        .any(|module| !module.raw_sentences().is_empty())
    {
        return Ok(modules);
    }

    let prunable = collect_prunable_functions(&modules, root, policy);
    if prunable.is_empty() {
        return Ok(modules);
    }

    let fresh_generators = collect_fresh_generators(&modules);
    let mut roots = kept_roots;
    let mut by_head = BTreeMap::<StableItemId, Vec<&SemanticRule>>::new();

    for module in &modules {
        if let Some(configuration) = module.configuration() {
            let mut pending = configuration.initializer().iter().collect::<Vec<_>>();
            while let Some(cell) = pending.pop() {
                match cell.content() {
                    FixedInitializerContent::Term { term } => {
                        collect_term_applications(term, &mut roots);
                    }
                    FixedInitializerContent::Children { children } => pending.extend(children),
                }
            }
            for variable in configuration.variables() {
                if let Some(default) = variable.default() {
                    collect_term_applications(default, &mut roots);
                }
            }
        }
        for alias in module.context_aliases() {
            for cell in alias.body().cells() {
                collect_term_applications(cell.pattern(), &mut roots);
            }
        }
        for rule in module.sentences() {
            if let Some(head) = attached_prunable_head(module, rule, root, policy, &prunable) {
                by_head.entry(head).or_default().push(rule);
            } else {
                collect_rule_applications(rule, &fresh_generators, &mut roots);
            }
        }
    }

    // Transitively close `roots` across equations and `#Ceil` lemmas attached to prunable heads.
    let mut pending = roots
        .iter()
        .filter(|id| prunable.contains(*id))
        .cloned()
        .collect::<Vec<_>>();
    while let Some(head) = pending.pop() {
        let Some(rules) = by_head.get(&head) else {
            continue;
        };
        for rule in rules {
            let mut found = BTreeSet::new();
            collect_rule_applications(rule, &fresh_generators, &mut found);
            for target in found {
                if roots.insert(target.clone()) && prunable.contains(&target) {
                    pending.push(target);
                }
            }
        }
    }

    let kept_modules = modules
        .into_iter()
        .map(|module| {
            let kept_productions = module
                .productions()
                .iter()
                .filter(|production| {
                    !prunable.contains(production.id()) || roots.contains(production.id())
                })
                .cloned()
                .collect::<Vec<_>>();
            let kept_sentences = module
                .sentences()
                .filter(|rule| {
                    attached_prunable_head(&module, rule, root, policy, &prunable)
                        .is_none_or(|head| roots.contains(&head))
                })
                .cloned()
                .collect::<Vec<_>>();
            module
                .with_productions(kept_productions)
                .with_sentences(kept_sentences)
        })
        .collect();
    Ok(kept_modules)
}

fn collect_fresh_generators(modules: &[SemanticModule]) -> BTreeMap<SemanticSortRef, StableItemId> {
    let mut generators = BTreeMap::new();
    for module in modules {
        if module.is_spec() {
            continue;
        }
        for production in module.productions() {
            if production
                .attributes()
                .iter()
                .any(|attribute| matches!(attribute, ProductionAttribute::FreshGenerator { .. }))
            {
                generators.insert(production.result_sort().clone(), production.id().clone());
            }
        }
    }
    generators
}

fn collect_prunable_functions(
    modules: &[SemanticModule],
    root: &PackageId,
    policy: &PruningPolicy,
) -> BTreeSet<StableItemId> {
    let instance_keys = InstanceKeys::of(modules);
    let mut overload_targets = BTreeSet::<StableItemId>::new();
    let mut referenced_groups = BTreeSet::<ProductionGroupId>::new();
    for module in modules {
        for production in module.productions() {
            for attribute in production.attributes() {
                if let ProductionAttribute::Overload { target, .. } = attribute {
                    overload_targets.insert(target.clone());
                }
            }
        }
        for precedence in module.precedences() {
            referenced_groups.extend(precedence.higher().iter().cloned());
            referenced_groups.extend(precedence.lower().iter().cloned());
        }
        for assoc in module.associativities() {
            referenced_groups.extend(assoc.groups().iter().cloned());
        }
    }

    let mut prunable = BTreeSet::<StableItemId>::new();
    for module in modules {
        if module.is_spec() {
            continue;
        }
        for production in module.productions() {
            if is_prunable_function(
                production,
                root,
                policy,
                &instance_keys,
                &overload_targets,
                &referenced_groups,
            ) {
                prunable.insert(production.id().clone());
            }
        }
    }
    prunable
}

fn in_library_surface(id: &StableItemId, root: &PackageId, policy: &PruningPolicy) -> bool {
    if id.package() != root {
        return true;
    }
    policy
        .helper_modules
        .iter()
        .any(|prefix| !prefix.is_empty() && id.module_path().starts_with(prefix.as_slice()))
}

fn is_prunable_function(
    production: &SemanticProduction,
    root: &PackageId,
    policy: &PruningPolicy,
    instance_keys: &InstanceKeys,
    overload_targets: &BTreeSet<StableItemId>,
    referenced_groups: &BTreeSet<ProductionGroupId>,
) -> bool {
    if !in_library_surface(production.id(), root, policy) {
        return false;
    }
    let is_function = production
        .attributes()
        .iter()
        .any(|attribute| matches!(attribute, ProductionAttribute::Function { .. }));
    if !is_function {
        return false;
    }
    if is_program_syntax(production, instance_keys) {
        return false;
    }
    // A production asserted `program` is one its author states programs write, so it is a root
    // whether or not the assertion holds: where it cannot hold, the partition keeps it out of
    // the program syntax and says why (`krs::partition::not-program-syntax`), and pruning it
    // would drop that warning with the production, the assertion failing silently.
    if production
        .attributes()
        .iter()
        .any(|attribute| matches!(attribute, ProductionAttribute::Program { .. }))
    {
        return false;
    }
    if crate::ends::semantic_mark(production).is_some() {
        return false;
    }
    if overload_targets.contains(production.id()) {
        return false;
    }
    for attribute in production.attributes() {
        match attribute {
            ProductionAttribute::Overload { .. } => return false,
            ProductionAttribute::Group { group, .. } if referenced_groups.contains(group) => {
                return false;
            }
            _ => {}
        }
    }
    true
}

/// If `rule` defines or states a `#Ceil` simplification for a prunable function `head`, returns
/// `Some(head)` so the rule is kept iff `head` is reachable; otherwise returns `None` (making
/// `rule` a root sentence that is always kept and seeds its referenced functions).
fn attached_prunable_head(
    module: &SemanticModule,
    rule: &SemanticRule,
    root: &PackageId,
    policy: &PruningPolicy,
    prunable: &BTreeSet<StableItemId>,
) -> Option<StableItemId> {
    if module.is_spec()
        || rule.claim().is_some()
        || rule.anywhere().is_some()
        || !in_library_surface(rule.id(), root, policy)
    {
        return None;
    }
    match rule.kind() {
        SentenceKind::Equation | SentenceKind::Simplification => {}
        SentenceKind::Transition
        | SentenceKind::Alias
        | SentenceKind::Desugar
        | SentenceKind::Context
        | SentenceKind::Claim => return None,
    }
    let head = match rule.relational_body() {
        RuleBodyRef::Term(rewrite) => declared_root_application(rewrite.from()),
        RuleBodyRef::Predicate(body) => match body.lhs().kind() {
            IrMlKind::Ceil { term, .. } => declared_root_application(term),
            _ => None,
        },
        RuleBodyRef::Configuration { .. } => None,
    }?;
    prunable.contains(head).then(|| head.clone())
}

fn declared_root_application(mut term: &SemanticTerm) -> Option<&StableItemId> {
    while let IrTermKind::As { pattern, .. } = term.kind() {
        term = pattern;
    }
    match term.kind() {
        IrTermKind::Application {
            application: ApplicationRef::Declared(id),
            ..
        } => Some(id),
        _ => None,
    }
}

fn collect_rule_applications(
    rule: &SemanticRule,
    fresh_generators: &BTreeMap<SemanticSortRef, StableItemId>,
    symbols: &mut BTreeSet<StableItemId>,
) {
    for binder in rule.fresh() {
        if let Some(generator) = fresh_generators.get(binder.sort()) {
            symbols.insert(generator.clone());
        }
    }
    match rule.relational_body() {
        RuleBodyRef::Term(rewrite) => {
            collect_term_applications(rewrite.from(), symbols);
            collect_term_applications(rewrite.to(), symbols);
        }
        RuleBodyRef::Configuration { body, .. } => {
            for part in body.parts() {
                for term in part.terms() {
                    collect_term_applications(term, symbols);
                }
            }
        }
        RuleBodyRef::Predicate(body) => {
            for term in body.lhs().terms() {
                collect_term_applications(term, symbols);
            }
            for term in body.rhs().terms() {
                collect_term_applications(term, symbols);
            }
        }
    }
    if let Some(context) = rule.function_context() {
        for cell in context.cells().cells() {
            collect_term_applications(cell.pattern(), symbols);
        }
    }
    for condition in rule.requires().into_iter().chain(rule.ensures()) {
        for term in condition.terms() {
            collect_term_applications(term, symbols);
        }
    }
}

fn collect_term_applications(term: &SemanticTerm, symbols: &mut BTreeSet<StableItemId>) {
    let mut pending = vec![term];
    while let Some(current) = pending.pop() {
        if let IrTermKind::Application {
            application: ApplicationRef::Declared(id),
            ..
        } = current.kind()
        {
            symbols.insert(id.clone());
        }
        pending.extend(current.children());
    }
}

fn resolve_keep_roots(
    modules: &[SemanticModule],
    root: &PackageId,
    keep: &BTreeSet<String>,
    bundle: &DescriptorBundle,
) -> Result<BTreeSet<StableItemId>, DescriptorLoweringError> {
    if keep.is_empty() {
        return Ok(BTreeSet::new());
    }
    let crate_names = bundle.crate_names();
    let functions = modules
        .iter()
        .filter(|module| !module.is_spec())
        .flat_map(SemanticModule::productions)
        .filter(|production| {
            production
                .attributes()
                .iter()
                .any(|attribute| matches!(attribute, ProductionAttribute::Function { .. }))
        })
        .map(|production| {
            let id = production.id();
            let crate_name = crate_name_in(&crate_names, id.package());
            let mut full = Vec::with_capacity(id.module_path().len() + 2);
            full.push(crate_name);
            full.extend(id.module_path().iter().cloned());
            full.push(id.item_name().to_owned());
            (id.clone(), full)
        })
        .collect::<Vec<_>>();

    let mut resolved = BTreeSet::new();
    for entry in keep {
        let (root_only, raw) = entry
            .strip_prefix("crate::")
            .map_or((false, entry.as_str()), |rest| (true, rest));
        let query = raw.split("::").collect::<Vec<_>>();
        let matches = if root_only {
            functions
                .iter()
                .filter(|(id, full)| {
                    id.package() == root
                        && full.len() == query.len() + 1
                        && full[1..]
                            .iter()
                            .zip(query.iter())
                            .all(|(segment, expected)| segment == expected)
                })
                .collect::<Vec<_>>()
        } else {
            let exact = functions
                .iter()
                .filter(|(_, full)| full.len() == query.len() && suffix_matches(full, &query))
                .collect::<Vec<_>>();
            if exact.len() == 1 {
                exact
            } else {
                functions
                    .iter()
                    .filter(|(_, full)| suffix_matches(full, &query))
                    .collect::<Vec<_>>()
            }
        };
        match matches.as_slice() {
            [(id, _)] => {
                resolved.insert(id.clone());
            }
            [] => {
                return Err(DescriptorLoweringError::unsupported_shape(
                    "keep",
                    format!(
                        "`keep` entry `{entry}` matches no `#[k::function]` in this definition"
                    ),
                ));
            }
            many => {
                let names = many
                    .iter()
                    .map(|(_, full)| full.join("::"))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(DescriptorLoweringError::unsupported_shape(
                    "keep",
                    format!(
                        "`keep` entry `{entry}` is ambiguous; it matches: {names}. Name the fuller path"
                    ),
                ));
            }
        }
    }
    Ok(resolved)
}

fn suffix_matches(full: &[String], query: &[&str]) -> bool {
    !query.is_empty()
        && full.len() >= query.len()
        && full[full.len() - query.len()..]
            .iter()
            .zip(query.iter())
            .all(|(segment, expected)| segment == expected)
}
