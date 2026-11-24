//! A binder spelled as a name the definition declares
//! (`krs::analysis::binder-spells-declaration`).
//!
//! In a pattern a bare name that is not spelled as a constant (`IF`, `WORD_SIZE`) binds a variable
//! (BIND-1), and a variable matches every term of its sort. Where the name is also the name of a
//! sort, a constructor or function, or a constant that the definition declares (`Skip` beside
//! `Skip()`, `SortBool` beside `#[k::constant] const SortBool`), the text reads two ways: as the
//! declared item, which the name denotes everywhere else a term is written, and as a variable,
//! which is what the sentence states. The second reading matches anything, so a sentence written
//! to apply to one term applies to every term there, and nothing else says so: the sentence is
//! well formed, its coverage is complete, and only its applications differ from what its text
//! seems to say. That reading is refused, naming the binder and what it also names.
//!
//! The names are the definition's own: every sort, constructor or function, and constant of every
//! package the definition is built from, whatever the Rust module that writes the sentence
//! imports. A definition is one namespace of sorts and symbols, and a binder is a variable of the
//! whole definition's theory, so a name another module declares reads as that item to whoever
//! reads the sentence, imported or not; where Rust's own name resolution also sees the item
//! (a unit or tuple variant, or a constant, in scope), rustc refuses the binding first.
//!
//! A binder whose sort the sentence declares is a variable by the author's own statement, and is
//! the opt-out: a rule fn's typed parameter (`Skip: Term<Stmt>`), a readable rule's
//! `where Skip: Stmt`, a `cells!` rule's typed binder, an existential, fresh or universal binder.

use std::collections::{BTreeMap, BTreeSet};

use krs_ir::{
    DescriptorIndex, DescriptorPayload, ItemKind, ProtocolContextAliasBindingKind,
    ProtocolRuleBindingKind, SemanticIdKind, SourceRange, StableItemId,
};
use krs_ir_levels::{IrTermKind, RuleBodyRef, SemanticModule, SemanticRule, SemanticTerm};

use super::error::DescriptorLoweringError;

/// One binder spelled as a declared name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct BinderNameHit {
    /// The sentence that binds it.
    pub(crate) rule: StableItemId,
    /// The binder's name.
    pub(crate) binder: String,
    /// What the definition declares under that name, as the diagnostic names it
    /// ("the constructor or function `Skip` of `pkg`"), in declaration order.
    pub(crate) declared: Vec<String>,
    /// The binder's first occurrence in the sentence, where one is authored.
    pub(crate) range: Option<SourceRange>,
}

/// Refuses the first binder of the modules' sentences spelled as a declared name
/// ([module docs](self)), naming the others in the definition beside it.
///
/// # Errors
///
/// Returns [`DescriptorLoweringError::BinderSpellsDeclaration`] for the first such binder.
pub(super) fn check_binder_names(
    modules: &[SemanticModule],
    declarations: &DescriptorIndex<'_>,
) -> Result<(), DescriptorLoweringError> {
    let mut hits = binder_name_hits(modules, declarations).into_iter();
    let Some(first) = hits.next() else {
        return Ok(());
    };
    Err(DescriptorLoweringError::BinderSpellsDeclaration {
        rule: Box::new(first.rule),
        binder: first.binder,
        declared: first.declared,
        others: hits
            .map(|hit| format!("`{}` in `{}`", hit.binder, hit.rule.item_name()))
            .collect(),
        range: first.range.map(Box::new),
    })
}

/// Every binder of the modules' sentences spelled as a declared name, in module and sentence
/// order and, within a sentence, in the order of its variables.
pub(crate) fn binder_name_hits(
    modules: &[SemanticModule],
    declarations: &DescriptorIndex<'_>,
) -> Vec<BinderNameHit> {
    let names = declared_names(declarations);
    let mut hits = Vec::new();
    if names.is_empty() {
        return hits;
    }
    for rule in modules.iter().flat_map(SemanticModule::rules) {
        let declared_binders = declarations
            .get(rule.id())
            .map(|descriptor| typed_binders(descriptor.payload()))
            .unwrap_or_default();
        let mut seen = BTreeSet::new();
        for variable in rule.variables() {
            let id = variable.id();
            let name = match id.kind() {
                SemanticIdKind::Named => id.as_str(),
                SemanticIdKind::Local { name } => name,
                SemanticIdKind::Wildcard | SemanticIdKind::Anonymous { .. } => continue,
            };
            if name.contains(krs_ir::ir::RESERVED_MARKER)
                || declared_binders.contains(name)
                || !seen.insert(name.to_owned())
            {
                continue;
            }
            let Some(declared) = names.get(name) else {
                continue;
            };
            hits.push(BinderNameHit {
                rule: rule.id().clone(),
                binder: name.to_owned(),
                declared: declared.clone(),
                range: first_occurrence(rule, id.as_str()),
            });
        }
    }
    hits
}

/// The name of each sort, constructor or function, and constant the definition declares, with
/// what it names.
fn declared_names(declarations: &DescriptorIndex<'_>) -> BTreeMap<String, Vec<String>> {
    let mut names = BTreeMap::<String, Vec<String>>::new();
    for id in declarations.keys() {
        let what = match id.item_kind() {
            ItemKind::Sort => "the sort",
            ItemKind::Constructor => "the constructor or function",
            ItemKind::Constant => "the constant",
            _ => continue,
        };
        let name = id.item_name();
        if name.contains(krs_ir::ir::RESERVED_MARKER) {
            continue;
        }
        let path = id
            .module_path()
            .iter()
            .map(String::as_str)
            .chain([name])
            .collect::<Vec<_>>()
            .join("::");
        let entry = format!("{what} `{path}` of `{}`", id.package().cargo_name());
        let entries = names.entry(name.to_owned()).or_default();
        if !entries.contains(&entry) {
            entries.push(entry);
        }
    }
    names
}

/// The binders whose sort the sentence declares: the opt-out ([module docs](self)).
fn typed_binders(payload: &DescriptorPayload) -> BTreeSet<&str> {
    let mut names = BTreeSet::new();
    match payload {
        DescriptorPayload::StructuredRule(rule) => {
            names.extend(
                rule.typed_bindings
                    .iter()
                    .map(|binding| binding.name.as_str()),
            );
            names.extend(
                rule.existentials
                    .iter()
                    .chain(&rule.fresh)
                    .map(|binder| binder.name.as_str()),
            );
            if let Some(context) = &rule.function_context {
                names.extend(
                    context
                        .bindings
                        .iter()
                        .filter(|binding| {
                            matches!(binding.kind, ProtocolRuleBindingKind::Term { .. })
                        })
                        .map(|binding| binding.name.as_str()),
                );
            }
        }
        DescriptorPayload::HeadRule(rule) => {
            names.extend(
                rule.bindings
                    .iter()
                    .filter(|binding| binding.refinement.is_some())
                    .map(|binding| binding.name.as_str()),
            );
            names.extend(
                rule.existentials
                    .iter()
                    .chain(&rule.fresh)
                    .map(|binder| binder.name.as_str()),
            );
        }
        DescriptorPayload::ConfigurationRule(rule) => {
            names.extend(
                rule.bindings
                    .iter()
                    .filter(|binding| matches!(binding.kind, ProtocolRuleBindingKind::Term { .. }))
                    .map(|binding| binding.name.as_str()),
            );
            names.extend(
                rule.existentials
                    .iter()
                    .chain(&rule.fresh)
                    .chain(
                        rule.claim
                            .iter()
                            .flat_map(|claim| claim.universals.iter().chain(&claim.existentials)),
                    )
                    .map(|binder| binder.name.as_str()),
            );
        }
        DescriptorPayload::ContextAlias(alias) => {
            names.extend(
                alias
                    .bindings
                    .iter()
                    .filter(|binding| {
                        matches!(binding.kind, ProtocolContextAliasBindingKind::Term { .. })
                    })
                    .map(|binding| binding.name.as_str()),
            );
        }
        DescriptorPayload::Sort(_)
        | DescriptorPayload::Constructor(_)
        | DescriptorPayload::Grammar(_)
        | DescriptorPayload::FixedConfiguration(_)
        | DescriptorPayload::Cell(_)
        | DescriptorPayload::Constant(_) => {}
    }
    names
}

/// The authored range of the first occurrence of the variable `id` in `rule`, in its patterns
/// first, then its results and conditions.
fn first_occurrence(rule: &SemanticRule, id: &str) -> Option<SourceRange> {
    let mut terms = Vec::new();
    match rule.relational_body() {
        RuleBodyRef::Term(rewrite) => {
            terms.push(rewrite.from());
            terms.push(rewrite.to());
        }
        RuleBodyRef::Configuration { body, .. } => {
            for part in body.parts() {
                terms.extend(part.terms());
            }
        }
        RuleBodyRef::Predicate(body) => {
            terms.extend(body.lhs().terms());
            terms.extend(body.rhs().terms());
        }
    }
    if let Some(context) = rule.function_context() {
        terms.extend(
            context
                .cells()
                .cells()
                .iter()
                .map(krs_ir::FixedCellPattern::pattern),
        );
    }
    for condition in rule.requires().into_iter().chain(rule.ensures()) {
        terms.extend(condition.terms());
    }
    let mut pending = terms.into_iter().rev().collect::<Vec<&SemanticTerm>>();
    while let Some(term) = pending.pop() {
        if let IrTermKind::Variable { variable } = term.kind()
            && variable.as_str() == id
            && let Some(range) = term.origin().origin().exact_authored_range()
        {
            return Some(range);
        }
        pending.extend(term.children().into_iter().rev());
    }
    None
}
