//! The facts about a definition's declarations that the evaluation of a hooked application reads,
//! beyond the application itself.
//!
//! The evaluators reachable from the `BOOL`, `INT`, `STRING` and `FLOAT` hooks, and the checks
//! the evaluation entry applies around them, read a definition's sorts only through these
//! facts: the kind of a sort's domain values (the check that an argument's sort has the kind its
//! name gives the hooks' readers, the check of the domain values a hook built,
//! `STRING.string2token`'s result), whether a sort has domain values at all, and whether it is
//! hooked `KVAR.KVar`, whose elements are identifiers only (both `STRING.string2token`). The
//! subsort order is the last fact: it decides where a term of one sort stands at another, as an
//! injection. So a caller that has the declarations
//! of a definition without having loaded it, such as the frontend's constant fold before it
//! emits the definition, evaluates such an application exactly as the loaded definition would
//! ([`super::evaluate_declared`]).
//!
//! The `KEQUAL`, collection, `IO` and `SUBSTITUTION` evaluators, and the hooks a definition's
//! table serves, read more of a loaded definition (its sort graph's overlaps, its symbols, its
//! collection metadata, its hook table) and keep reading it from the definition.

use crate::{
    definition::BackendDefinition,
    term::{DomainKind, Sort, SortNode},
};

/// The declarations of a definition that decide how its hooked applications evaluate: the kind
/// of each sort's domain values, which sorts have domain values, which are hooked `KVAR.KVar`,
/// and the subsort order.
///
/// A definition states them in its own sorts (`Sort`): a loaded definition in its KORE sorts,
/// the frontend in the sorts it emits. Every implementation must give the answers the emitted
/// definition gives once it is loaded, so that an evaluation over these facts and one over the
/// loaded definition agree wherever the first gives a value. Facts without a loaded definition's
/// table of sorts ([`DeclarationFacts::loaded_sorts`]) leave unevaluated an application whose
/// arguments the readers would read only through that table (an Int at a sort hooked `INT.Int`
/// under another name), which the loaded definition then evaluates.
pub trait DeclarationFacts {
    type Sort;

    /// How the domain values of `sort` denote its elements: the kind
    /// [`DomainKind::of_declared_sort`] derives from the sort head's declaration, or `None` when
    /// the sort has no domain values or no kind.
    fn domain_kind(&self, sort: &Self::Sort) -> Option<DomainKind>;

    /// Whether the head of `sort` is declared with domain values (`hasDomainValues`).
    fn has_domain_values(&self, sort: &Self::Sort) -> bool;

    /// Whether `sort` is a sort without arguments whose head is declared with the sort hook
    /// `KVAR.KVar` ([`k_rust_domain::KVAR_HOOK`]), whatever it is named: its elements are the
    /// identifiers of [`k_rust_domain::is_kvar_text`] (kk:t742-kvar-sort), a bound its kind,
    /// [`DomainKind::UnknownHook`], does not carry. `STRING.string2token` reads it.
    fn is_kvar_sort(&self, sort: &Self::Sort) -> bool;

    /// Whether `sub` is `sup` or a subsort of it in the order the definition's subsort axioms
    /// state. An open question (a sort variable, an undeclared sort) is not a subsort.
    fn check_subsort(&self, sub: &Self::Sort, sup: &Self::Sort) -> bool;

    /// The loaded definition's table of sorts, for the domain readers inside a hook evaluation,
    /// which see a term and no facts (`super::HookSorts`): with it they read a domain value at a
    /// sort hooked with a builtin domain under another name as that builtin's value. `None`
    /// where the facts are not a loaded definition's (the frontend's constant fold), whose
    /// readers then read the builtin's name only and leave such an application as written.
    fn loaded_sorts(&self) -> Option<&LoadedSorts> {
        None
    }
}

/// A loaded definition's table of sorts ([`DeclarationFacts::loaded_sorts`]).
pub type LoadedSorts =
    std::sync::Arc<std::collections::BTreeMap<crate::term::Name, crate::definition::SortInfo>>;

impl DeclarationFacts for BackendDefinition {
    type Sort = Sort;

    fn loaded_sorts(&self) -> Option<&LoadedSorts> {
        Some(self.sort_table())
    }

    fn domain_kind(&self, sort: &Sort) -> Option<DomainKind> {
        Self::domain_kind(self, sort)
    }

    fn has_domain_values(&self, sort: &Sort) -> bool {
        matches!(sort.node(), SortNode::Application { name, .. }
            if self.sorts().get(name).is_some_and(|info| info.has_domain_values))
    }

    fn is_kvar_sort(&self, sort: &Sort) -> bool {
        matches!(sort.node(), SortNode::Application { name, arguments } if arguments.is_empty()
            && self.sorts().get(name).is_some_and(|info| {
                info.hook.as_deref() == Some(k_rust_domain::KVAR_HOOK)
            }))
    }

    fn check_subsort(&self, sub: &Sort, sup: &Sort) -> bool {
        matches!(self.sort_graph().check_subsort(sub, sup), Ok(true))
    }
}
